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

private theorem interval256 : (List.range' 256 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 256 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval257 : (List.range' 257 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 257 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval258 : (List.range' 258 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 258 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval259 : (List.range' 259 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 259 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval260 : (List.range' 260 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 260 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval261 : (List.range' 261 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 261 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval262 : (List.range' 262 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 262 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval263 : (List.range' 263 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 263 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval264 : (List.range' 264 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 264 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval265 : (List.range' 265 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 265 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval266 : (List.range' 266 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 266 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval267 : (List.range' 267 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 267 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval268 : (List.range' 268 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 268 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval269 : (List.range' 269 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 269 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval270 : (List.range' 270 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 270 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval271 : (List.range' 271 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 271 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval272 : (List.range' 272 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 272 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval273 : (List.range' 273 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 273 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval274 : (List.range' 274 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 274 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval275 : (List.range' 275 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 275 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval276 : (List.range' 276 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 276 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval277 : (List.range' 277 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 277 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval278 : (List.range' 278 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 278 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval279 : (List.range' 279 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 279 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval280 : (List.range' 280 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 280 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval281 : (List.range' 281 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 281 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval282 : (List.range' 282 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 282 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval285 : (List.range' 285 4).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 285 4 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval289 : (List.range' 289 5).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 289 5 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval294 : (List.range' 294 6).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 294 6 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval300 : (List.range' 300 8).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 300 8 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval308 : (List.range' 308 3).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 308 3 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval311 : (List.range' 311 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 311 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval312 : (List.range' 312 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 312 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval313 : (List.range' 313 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 313 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval314 : (List.range' 314 2).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 314 2 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval316 : (List.range' 316 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 316 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval317 : (List.range' 317 2).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 317 2 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval319 : (List.range' 319 1).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 319 1 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

theorem wSweepAChecked4 : (List.range' 256 64).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range'_1.mp hi
  by_cases bound : i<257
  · exact List.all_eq_true.mp interval256 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<258
  · exact List.all_eq_true.mp interval257 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<259
  · exact List.all_eq_true.mp interval258 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<260
  · exact List.all_eq_true.mp interval259 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<261
  · exact List.all_eq_true.mp interval260 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<262
  · exact List.all_eq_true.mp interval261 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<263
  · exact List.all_eq_true.mp interval262 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<264
  · exact List.all_eq_true.mp interval263 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<265
  · exact List.all_eq_true.mp interval264 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<266
  · exact List.all_eq_true.mp interval265 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<267
  · exact List.all_eq_true.mp interval266 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<268
  · exact List.all_eq_true.mp interval267 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<269
  · exact List.all_eq_true.mp interval268 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<270
  · exact List.all_eq_true.mp interval269 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<271
  · exact List.all_eq_true.mp interval270 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<272
  · exact List.all_eq_true.mp interval271 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<273
  · exact List.all_eq_true.mp interval272 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<274
  · exact List.all_eq_true.mp interval273 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<275
  · exact List.all_eq_true.mp interval274 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<276
  · exact List.all_eq_true.mp interval275 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<277
  · exact List.all_eq_true.mp interval276 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<278
  · exact List.all_eq_true.mp interval277 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<279
  · exact List.all_eq_true.mp interval278 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<280
  · exact List.all_eq_true.mp interval279 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<281
  · exact List.all_eq_true.mp interval280 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<282
  · exact List.all_eq_true.mp interval281 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<285
  · exact List.all_eq_true.mp interval282 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<289
  · exact List.all_eq_true.mp interval285 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<294
  · exact List.all_eq_true.mp interval289 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<300
  · exact List.all_eq_true.mp interval294 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<308
  · exact List.all_eq_true.mp interval300 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<311
  · exact List.all_eq_true.mp interval308 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<312
  · exact List.all_eq_true.mp interval311 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<313
  · exact List.all_eq_true.mp interval312 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<314
  · exact List.all_eq_true.mp interval313 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<316
  · exact List.all_eq_true.mp interval314 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<317
  · exact List.all_eq_true.mp interval316 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<319
  · exact List.all_eq_true.mp interval317 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp interval319 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical
