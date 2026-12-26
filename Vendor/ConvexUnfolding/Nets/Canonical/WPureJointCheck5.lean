module
public import ConvexUnfolding.Nets.Canonical.WPureJointData
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Integer coefficient checks for pure row chunks 240 through 287.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem rows240 : (List.range' 240 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows244 : (List.range' 244 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows248 : (List.range' 248 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows252 : (List.range' 252 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows256 : (List.range' 256 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows260 : (List.range' 260 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows264 : (List.range' 264 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows268 : (List.range' 268 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows272 : (List.range' 272 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows276 : (List.range' 276 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows280 : (List.range' 280 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem rows284 : (List.range' 284 4).all jointChunk=true := by rw [← jointChunkF_eq]; decide +kernel

theorem block5 (j : Nat) (hl : 240≤j) (hu : j<288) : jointChunk j=true := by
  by_cases h : j<244
  · exact List.all_eq_true.mp rows240 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<248
  · exact List.all_eq_true.mp rows244 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<252
  · exact List.all_eq_true.mp rows248 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<256
  · exact List.all_eq_true.mp rows252 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<260
  · exact List.all_eq_true.mp rows256 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<264
  · exact List.all_eq_true.mp rows260 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<268
  · exact List.all_eq_true.mp rows264 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<272
  · exact List.all_eq_true.mp rows268 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<276
  · exact List.all_eq_true.mp rows272 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<280
  · exact List.all_eq_true.mp rows276 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : j<284
  · exact List.all_eq_true.mp rows280 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp rows284 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.PureKeys
