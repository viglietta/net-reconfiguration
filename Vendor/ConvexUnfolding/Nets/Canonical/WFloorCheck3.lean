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

theorem start192 : (List.range' 192 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start200 : (List.range' 200 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start208 : (List.range' 208 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start216 : (List.range' 216 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start224 : (List.range' 224 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start232 : (List.range' 232 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start240 : (List.range' 240 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start248 : (List.range' 248 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem floorBlock3 (j : Nat) (hl : 192≤j) (hu : j<256) : floorChunk j=true := by
  by_cases z : j<200
  · exact List.all_eq_true.mp start192 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<208
  · exact List.all_eq_true.mp start200 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<216
  · exact List.all_eq_true.mp start208 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<224
  · exact List.all_eq_true.mp start216 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<232
  · exact List.all_eq_true.mp start224 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<240
  · exact List.all_eq_true.mp start232 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<248
  · exact List.all_eq_true.mp start240 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp start248 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
