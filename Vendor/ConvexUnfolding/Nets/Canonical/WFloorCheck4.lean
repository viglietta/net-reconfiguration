module
public import ConvexUnfolding.Nets.Canonical.WFloorCache
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Integer lower bounds on the inherited positive pure coefficient.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.FloorRows
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem start256 : (List.range' 256 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start264 : (List.range' 264 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start272 : (List.range' 272 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start280 : (List.range' 280 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start288 : (List.range' 288 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start296 : (List.range' 296 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start304 : (List.range' 304 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start312 : (List.range' 312 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem floorBlock4 (j : Nat) (hl : 256≤j) (hu : j<320) : floorChunk j=true := by
  by_cases z : j<264
  · exact List.all_eq_true.mp start256 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<272
  · exact List.all_eq_true.mp start264 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<280
  · exact List.all_eq_true.mp start272 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<288
  · exact List.all_eq_true.mp start280 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<296
  · exact List.all_eq_true.mp start288 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<304
  · exact List.all_eq_true.mp start296 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<312
  · exact List.all_eq_true.mp start304 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp start312 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
