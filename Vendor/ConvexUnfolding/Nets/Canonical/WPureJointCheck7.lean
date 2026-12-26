module
public import ConvexUnfolding.Nets.Canonical.WPureJointData
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer coefficient checks for pure row chunks 336 through 360.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem rows336 : (List.range' 336 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows340 : (List.range' 340 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows344 : (List.range' 344 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows348 : (List.range' 348 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows352 : (List.range' 352 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows356 : (List.range' 356 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows360 : (List.range' 360 1).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem block7 (j : Nat) (hl : 336≤j) (hu : j<361) : jointChunk j=true := by
  by_cases h : j<340
  · exact List.all_eq_true.mp rows336 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<344
  · exact List.all_eq_true.mp rows340 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<348
  · exact List.all_eq_true.mp rows344 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<352
  · exact List.all_eq_true.mp rows348 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<356
  · exact List.all_eq_true.mp rows352 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<360
  · exact List.all_eq_true.mp rows356 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp rows360 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.PureKeys
