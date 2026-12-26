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

private theorem interval1280 : (List.range' 1280 8).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := fastRanks1280

private theorem interval1288 : (List.range' 1288 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1288 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1291 : (List.range' 1291 2).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1291 2 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1293 : (List.range' 1293 2).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1293 2 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1295 : (List.range' 1295 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1295 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1298 : (List.range' 1298 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1298 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1301 : (List.range' 1301 2).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1301 2 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1303 : (List.range' 1303 2).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1303 2 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1305 : (List.range' 1305 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1305 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1309 : (List.range' 1309 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1309 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1313 : (List.range' 1313 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1313 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1316 : (List.range' 1316 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1316 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1319 : (List.range' 1319 2).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1319 2 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1321 : (List.range' 1321 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1321 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1325 : (List.range' 1325 5).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1325 5 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1330 : (List.range' 1330 5).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1330 5 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1335 : (List.range' 1335 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1335 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1339 : (List.range' 1339 2).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1339 2 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval1341 : (List.range' 1341 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1341 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

theorem wSweepAChecked20 : (List.range' 1280 64).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range'_1.mp hi
  by_cases bound : i<1288
  · exact List.all_eq_true.mp interval1280 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1291
  · exact List.all_eq_true.mp interval1288 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1293
  · exact List.all_eq_true.mp interval1291 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1295
  · exact List.all_eq_true.mp interval1293 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1298
  · exact List.all_eq_true.mp interval1295 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1301
  · exact List.all_eq_true.mp interval1298 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1303
  · exact List.all_eq_true.mp interval1301 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1305
  · exact List.all_eq_true.mp interval1303 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1309
  · exact List.all_eq_true.mp interval1305 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1313
  · exact List.all_eq_true.mp interval1309 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1316
  · exact List.all_eq_true.mp interval1313 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1319
  · exact List.all_eq_true.mp interval1316 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1321
  · exact List.all_eq_true.mp interval1319 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1325
  · exact List.all_eq_true.mp interval1321 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1330
  · exact List.all_eq_true.mp interval1325 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1335
  · exact List.all_eq_true.mp interval1330 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1339
  · exact List.all_eq_true.mp interval1335 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<1341
  · exact List.all_eq_true.mp interval1339 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp interval1341 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical
