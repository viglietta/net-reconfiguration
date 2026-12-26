module
public import ConvexUnfolding.Nets.Canonical.WPureJointData
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer coefficient checks for pure row chunks 144 through 191.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem rows144 : (List.range' 144 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows148 : (List.range' 148 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows152 : (List.range' 152 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows156 : (List.range' 156 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows160 : (List.range' 160 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows164 : (List.range' 164 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows168 : (List.range' 168 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows172 : (List.range' 172 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows176 : (List.range' 176 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows180 : (List.range' 180 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows184 : (List.range' 184 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows188 : (List.range' 188 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem block3 (j : Nat) (hl : 144≤j) (hu : j<192) : jointChunk j=true := by
  by_cases h : j<148
  · exact List.all_eq_true.mp rows144 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<152
  · exact List.all_eq_true.mp rows148 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<156
  · exact List.all_eq_true.mp rows152 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<160
  · exact List.all_eq_true.mp rows156 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<164
  · exact List.all_eq_true.mp rows160 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<168
  · exact List.all_eq_true.mp rows164 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<172
  · exact List.all_eq_true.mp rows168 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<176
  · exact List.all_eq_true.mp rows172 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<180
  · exact List.all_eq_true.mp rows176 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<184
  · exact List.all_eq_true.mp rows180 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<188
  · exact List.all_eq_true.mp rows184 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp rows188 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.PureKeys
