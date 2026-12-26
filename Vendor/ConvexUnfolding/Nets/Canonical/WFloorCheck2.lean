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

theorem start128 : (List.range' 128 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start136 : (List.range' 136 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start144 : (List.range' 144 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start152 : (List.range' 152 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start160 : (List.range' 160 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start168 : (List.range' 168 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start176 : (List.range' 176 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start184 : (List.range' 184 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem floorBlock2 (j : Nat) (hl : 128≤j) (hu : j<192) : floorChunk j=true := by
  by_cases z : j<136
  · exact List.all_eq_true.mp start128 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<144
  · exact List.all_eq_true.mp start136 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<152
  · exact List.all_eq_true.mp start144 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<160
  · exact List.all_eq_true.mp start152 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<168
  · exact List.all_eq_true.mp start160 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<176
  · exact List.all_eq_true.mp start168 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<184
  · exact List.all_eq_true.mp start176 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp start184 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
