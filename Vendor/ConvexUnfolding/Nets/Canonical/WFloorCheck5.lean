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

theorem start320 : (List.range' 320 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start328 : (List.range' 328 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start336 : (List.range' 336 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start344 : (List.range' 344 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start352 : (List.range' 352 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start360 : (List.range' 360 1).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem floorBlock5 (j : Nat) (hl : 320≤j) (hu : j<361) : floorChunk j=true := by
  by_cases z : j<328
  · exact List.all_eq_true.mp start320 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<336
  · exact List.all_eq_true.mp start328 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<344
  · exact List.all_eq_true.mp start336 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<352
  · exact List.all_eq_true.mp start344 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<360
  · exact List.all_eq_true.mp start352 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp start360 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
