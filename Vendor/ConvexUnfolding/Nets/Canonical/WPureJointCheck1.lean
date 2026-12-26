module
public import ConvexUnfolding.Nets.Canonical.WPureJointData
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer coefficient checks for pure row chunks 48 through 95.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem rows48 : (List.range' 48 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows52 : (List.range' 52 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows56 : (List.range' 56 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows60 : (List.range' 60 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows64 : (List.range' 64 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows68 : (List.range' 68 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows72 : (List.range' 72 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows76 : (List.range' 76 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows80 : (List.range' 80 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows84 : (List.range' 84 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows88 : (List.range' 88 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows92 : (List.range' 92 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem block1 (j : Nat) (hl : 48≤j) (hu : j<96) : jointChunk j=true := by
  by_cases h : j<52
  · exact List.all_eq_true.mp rows48 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<56
  · exact List.all_eq_true.mp rows52 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<60
  · exact List.all_eq_true.mp rows56 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<64
  · exact List.all_eq_true.mp rows60 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<68
  · exact List.all_eq_true.mp rows64 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<72
  · exact List.all_eq_true.mp rows68 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<76
  · exact List.all_eq_true.mp rows72 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<80
  · exact List.all_eq_true.mp rows76 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<84
  · exact List.all_eq_true.mp rows80 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<88
  · exact List.all_eq_true.mp rows84 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<92
  · exact List.all_eq_true.mp rows88 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp rows92 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.PureKeys
