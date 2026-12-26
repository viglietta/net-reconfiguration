module
public import ConvexUnfolding.Nets.Canonical.WFloorCachePilot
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

theorem start0 : (List.range' 0 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start16 : (List.range' 16 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start24 : (List.range' 24 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start32 : (List.range' 32 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start40 : (List.range' 40 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start48 : (List.range' 48 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem start56 : (List.range' 56 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel

theorem floorBlock0 (j : Nat) (hl : 0≤j) (hu : j<64) : floorChunk j=true := by
  by_cases z : j<8
  · exact List.all_eq_true.mp start0 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<16
  · exact List.all_eq_true.mp start8 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<24
  · exact List.all_eq_true.mp start16 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<32
  · exact List.all_eq_true.mp start24 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<40
  · exact List.all_eq_true.mp start32 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<48
  · exact List.all_eq_true.mp start40 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases z : j<56
  · exact List.all_eq_true.mp start48 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp start56 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
