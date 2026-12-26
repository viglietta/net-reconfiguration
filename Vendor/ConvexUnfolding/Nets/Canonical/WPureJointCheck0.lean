module
public import ConvexUnfolding.Nets.Canonical.WPureJointData
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer coefficient checks for pure row chunks 0 through 47.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem rows0 : (List.range' 0 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows4 : (List.range' 4 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows8 : (List.range' 8 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows12 : (List.range' 12 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows16 : (List.range' 16 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows20 : (List.range' 20 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows24 : (List.range' 24 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows28 : (List.range' 28 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows32 : (List.range' 32 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows36 : (List.range' 36 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows40 : (List.range' 40 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows44 : (List.range' 44 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem block0 (j : Nat) (hl : 0≤j) (hu : j<48) : jointChunk j=true := by
  by_cases h : j<4
  · exact List.all_eq_true.mp rows0 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<8
  · exact List.all_eq_true.mp rows4 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<12
  · exact List.all_eq_true.mp rows8 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<16
  · exact List.all_eq_true.mp rows12 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<20
  · exact List.all_eq_true.mp rows16 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<24
  · exact List.all_eq_true.mp rows20 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<28
  · exact List.all_eq_true.mp rows24 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<32
  · exact List.all_eq_true.mp rows28 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<36
  · exact List.all_eq_true.mp rows32 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<40
  · exact List.all_eq_true.mp rows36 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<44
  · exact List.all_eq_true.mp rows40 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp rows44 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.PureKeys
