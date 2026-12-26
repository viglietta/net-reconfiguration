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

private theorem interval448 : (List.range' 448 6).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 448 6 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval454 : (List.range' 454 8).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 454 8 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval462 : (List.range' 462 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 462 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval463 : (List.range' 463 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 463 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval467 : (List.range' 467 8).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 467 8 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval475 : (List.range' 475 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 475 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval485 : (List.range' 485 9).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 485 9 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval494 : (List.range' 494 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 494 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval498 : (List.range' 498 8).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 498 8 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval506 : (List.range' 506 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 506 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval507 : (List.range' 507 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 507 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval511 : (List.range' 511 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 511 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

theorem wSweepAChecked7 : (List.range' 448 64).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range'_1.mp hi
  by_cases bound : i<454
  · exact List.all_eq_true.mp interval448 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<462
  · exact List.all_eq_true.mp interval454 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<463
  · exact List.all_eq_true.mp interval462 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<467
  · exact List.all_eq_true.mp interval463 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<475
  · exact List.all_eq_true.mp interval467 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<485
  · exact List.all_eq_true.mp interval475 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<494
  · exact List.all_eq_true.mp interval485 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<498
  · exact List.all_eq_true.mp interval494 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<506
  · exact List.all_eq_true.mp interval498 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<507
  · exact List.all_eq_true.mp interval506 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<511
  · exact List.all_eq_true.mp interval507 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp interval511 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical
