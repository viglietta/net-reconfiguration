module
public import ConvexUnfolding.Nets.Canonical.WPureJointData
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer coefficient checks for pure row chunks 288 through 335.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem rows288 : (List.range' 288 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows292 : (List.range' 292 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows296 : (List.range' 296 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows300 : (List.range' 300 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows304 : (List.range' 304 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows308 : (List.range' 308 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows312 : (List.range' 312 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows316 : (List.range' 316 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows320 : (List.range' 320 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows324 : (List.range' 324 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows328 : (List.range' 328 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows332 : (List.range' 332 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem block6 (j : Nat) (hl : 288≤j) (hu : j<336) : jointChunk j=true := by
  by_cases h : j<292
  · exact List.all_eq_true.mp rows288 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<296
  · exact List.all_eq_true.mp rows292 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<300
  · exact List.all_eq_true.mp rows296 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<304
  · exact List.all_eq_true.mp rows300 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<308
  · exact List.all_eq_true.mp rows304 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<312
  · exact List.all_eq_true.mp rows308 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<316
  · exact List.all_eq_true.mp rows312 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<320
  · exact List.all_eq_true.mp rows316 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<324
  · exact List.all_eq_true.mp rows320 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<328
  · exact List.all_eq_true.mp rows324 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<332
  · exact List.all_eq_true.mp rows328 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp rows332 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.PureKeys
