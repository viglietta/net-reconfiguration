module
public import ConvexUnfolding.Nets.Canonical.WPureJointData
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer coefficient checks for pure row chunks 96 through 143.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem rows96 : (List.range' 96 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows100 : (List.range' 100 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows104 : (List.range' 104 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows108 : (List.range' 108 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows112 : (List.range' 112 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows116 : (List.range' 116 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows120 : (List.range' 120 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows124 : (List.range' 124 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows128 : (List.range' 128 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows132 : (List.range' 132 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows136 : (List.range' 136 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows140 : (List.range' 140 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem block2 (j : Nat) (hl : 96≤j) (hu : j<144) : jointChunk j=true := by
  by_cases h : j<100
  · exact List.all_eq_true.mp rows96 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<104
  · exact List.all_eq_true.mp rows100 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<108
  · exact List.all_eq_true.mp rows104 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<112
  · exact List.all_eq_true.mp rows108 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<116
  · exact List.all_eq_true.mp rows112 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<120
  · exact List.all_eq_true.mp rows116 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<124
  · exact List.all_eq_true.mp rows120 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<128
  · exact List.all_eq_true.mp rows124 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<132
  · exact List.all_eq_true.mp rows128 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<136
  · exact List.all_eq_true.mp rows132 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<140
  · exact List.all_eq_true.mp rows136 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp rows140 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.PureKeys
