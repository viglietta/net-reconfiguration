module
public import ConvexUnfolding.Nets.Canonical.WJointSlotSound
public import ConvexUnfolding.Nets.Canonical.WFieldA6
public import ConvexUnfolding.Nets.Canonical.WFieldA6T
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Exact row transfer for A velocity slot 6 on the common 939-name table.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys.S6
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def projection6 : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
  [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 0, 62],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],
  [0, 0, 65, 66, 67, 68, 69, 0, 0, 0, 70, 0, 71, 0, 72, 0, 73, 74, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 77, 78, 0, 0, 79, 80, 81],
  [82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 0, 94, 95, 0, 0, 0, 0, 0, 96, 97, 98, 0, 99, 0, 100, 0, 101, 0, 0, 0],
  [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 0, 131, 132],
  [133, 134, 135, 0, 0, 0, 136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137, 0, 0, 138, 139, 140, 141, 142, 0, 0],
  [0, 143, 0, 144, 0, 145, 0, 146, 147, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private theorem indexAt0 : (List.range' 0 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt128 : (List.range' 128 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt256 : (List.range' 256 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt384 : (List.range' 384 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt512 : (List.range' 512 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt640 : (List.range' 640 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt768 : (List.range' 768 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt896 : (List.range' 896 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt1024 : (List.range' 1024 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt1152 : (List.range' 1152 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt1280 : (List.range' 1280 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt1408 : (List.range' 1408 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt1536 : (List.range' 1536 128).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel
private theorem indexAt1664 : (List.range' 1664 86).all (matchIndices WSlot6.corners projection6)=true := by rw [matchIndices_eq_F, ← WSlot6.cornersT_eq]; decide +kernel

private theorem indices (h : Nat) (hh : h<1750) : matchIndices WSlot6.corners projection6 h=true := by
  by_cases t : h<128
  · exact List.all_eq_true.mp indexAt0 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<256
  · exact List.all_eq_true.mp indexAt128 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<384
  · exact List.all_eq_true.mp indexAt256 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<512
  · exact List.all_eq_true.mp indexAt384 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<640
  · exact List.all_eq_true.mp indexAt512 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<768
  · exact List.all_eq_true.mp indexAt640 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<896
  · exact List.all_eq_true.mp indexAt768 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<1024
  · exact List.all_eq_true.mp indexAt896 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<1152
  · exact List.all_eq_true.mp indexAt1024 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<1280
  · exact List.all_eq_true.mp indexAt1152 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<1408
  · exact List.all_eq_true.mp indexAt1280 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<1536
  · exact List.all_eq_true.mp indexAt1408 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases t : h<1664
  · exact List.all_eq_true.mp indexAt1536 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp indexAt1664 h (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

theorem pure_from_joint (j : Nat) (h : jointChunk j=true) : (rpA.getD j []).all (fun c => boundedRowTest fcA WSlot6.value 1750 6 c (loPure 6))=true := by
  apply from_joint_slot 6 _ WSlot6.values WSlot6.corners projection6 (fun _ _ => rfl) indices (by rfl) (by decide +kernel) _ j h
  decide +kernel

#print axioms pure_from_joint
end ConvexUnfolding.SectionJ.Canonical.PureKeys.S6
