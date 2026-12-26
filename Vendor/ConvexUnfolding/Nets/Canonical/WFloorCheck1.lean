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

theorem start64 : (List.range' 64 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start72 : (List.range' 72 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start80 : (List.range' 80 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start88 : (List.range' 88 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start96 : (List.range' 96 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start104 : (List.range' 104 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start112 : (List.range' 112 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start120 : (List.range' 120 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem floorBlock1 (j : Nat) (hl : 64≤j) (hu : j<128) : floorChunk j=true := by
  by_cases z : j<72
  · exact List.all_eq_true.mp start64 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<80
  · exact List.all_eq_true.mp start72 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<88
  · exact List.all_eq_true.mp start80 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<96
  · exact List.all_eq_true.mp start88 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<104
  · exact List.all_eq_true.mp start96 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<112
  · exact List.all_eq_true.mp start104 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<120
  · exact List.all_eq_true.mp start112 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp start120 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
