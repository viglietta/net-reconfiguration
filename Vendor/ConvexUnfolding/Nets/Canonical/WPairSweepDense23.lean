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

private theorem interval1472 : (List.range' 1472 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1472 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1482 : (List.range' 1482 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1482 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1492 : (List.range' 1492 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1492 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1502 : (List.range' 1502 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1502 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1512 : (List.range' 1512 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1512 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1522 : (List.range' 1522 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1522 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1532 : (List.range' 1532 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1532 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

theorem wSweepAChecked23 : (List.range' 1472 64).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range'_1.mp hi
  by_cases bound : i<1482
  · exact List.all_eq_true.mp interval1472 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1492
  · exact List.all_eq_true.mp interval1482 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1502
  · exact List.all_eq_true.mp interval1492 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1512
  · exact List.all_eq_true.mp interval1502 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1522
  · exact List.all_eq_true.mp interval1512 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1532
  · exact List.all_eq_true.mp interval1522 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp interval1532 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical
