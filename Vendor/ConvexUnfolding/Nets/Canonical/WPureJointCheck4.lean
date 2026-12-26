module
public import ConvexUnfolding.Nets.Canonical.WPureJointData
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer coefficient checks for pure row chunks 192 through 239.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem rows192 : (List.range' 192 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows196 : (List.range' 196 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows200 : (List.range' 200 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows204 : (List.range' 204 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows208 : (List.range' 208 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows212 : (List.range' 212 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows216 : (List.range' 216 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows220 : (List.range' 220 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows224 : (List.range' 224 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows228 : (List.range' 228 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows232 : (List.range' 232 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows236 : (List.range' 236 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem block4 (j : Nat) (hl : 192≤j) (hu : j<240) : jointChunk j=true := by
  by_cases h : j<196
  · exact List.all_eq_true.mp rows192 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<200
  · exact List.all_eq_true.mp rows196 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<204
  · exact List.all_eq_true.mp rows200 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<208
  · exact List.all_eq_true.mp rows204 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<212
  · exact List.all_eq_true.mp rows208 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<216
  · exact List.all_eq_true.mp rows212 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<220
  · exact List.all_eq_true.mp rows216 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<224
  · exact List.all_eq_true.mp rows220 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<228
  · exact List.all_eq_true.mp rows224 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<232
  · exact List.all_eq_true.mp rows228 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<236
  · exact List.all_eq_true.mp rows232 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp rows236 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.PureKeys
