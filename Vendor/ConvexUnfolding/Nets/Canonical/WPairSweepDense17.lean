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

private theorem interval1088 : (List.range' 1088 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1088 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1098 : (List.range' 1098 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1098 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1108 : (List.range' 1108 9).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1108 9 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1117 : (List.range' 1117 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1117 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1120 : (List.range' 1120 8).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1120 8 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1128 : (List.range' 1128 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1128 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1131 : (List.range' 1131 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1131 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1141 : (List.range' 1141 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1141 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1151 : (List.range' 1151 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1151 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

theorem wSweepAChecked17 : (List.range' 1088 64).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range'_1.mp hi
  by_cases bound : i<1098
  · exact List.all_eq_true.mp interval1088 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1108
  · exact List.all_eq_true.mp interval1098 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1117
  · exact List.all_eq_true.mp interval1108 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1120
  · exact List.all_eq_true.mp interval1117 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1128
  · exact List.all_eq_true.mp interval1120 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1131
  · exact List.all_eq_true.mp interval1128 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1141
  · exact List.all_eq_true.mp interval1131 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1151
  · exact List.all_eq_true.mp interval1141 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp interval1151 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical
