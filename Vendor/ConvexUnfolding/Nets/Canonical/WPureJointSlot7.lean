module
public import ConvexUnfolding.Nets.Canonical.WJointSlotSound
public import ConvexUnfolding.Nets.Canonical.WFieldA7
public import ConvexUnfolding.Nets.Canonical.WFieldA7T
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Exact row transfer for A velocity slot 7 on the common 939-name table.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys.S7
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def projection7 : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
  [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81],
  [82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113],
  [114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 0, 138, 139, 140, 141, 142, 143, 144],
  [145, 146, 147, 148, 149, 150, 151, 152, 0, 153, 154, 0, 0, 0, 0, 0, 155, 156, 157, 0, 158, 0, 159, 0, 160, 0, 0, 0, 161, 162, 163, 164],
  [165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 0, 190, 191, 192, 193, 194, 0],
  [195, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 196, 0, 0, 197, 198, 199, 200, 201, 0, 0, 0, 202, 0, 203, 0, 204],
  [0, 205, 206, 207, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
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

private theorem indexAt0 : (List.range' 0 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt128 : (List.range' 128 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt256 : (List.range' 256 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt384 : (List.range' 384 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt512 : (List.range' 512 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt640 : (List.range' 640 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt768 : (List.range' 768 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt896 : (List.range' 896 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt1024 : (List.range' 1024 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt1152 : (List.range' 1152 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt1280 : (List.range' 1280 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt1408 : (List.range' 1408 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt1536 : (List.range' 1536 128).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel
private theorem indexAt1664 : (List.range' 1664 86).all (matchIndices WSlot7.corners projection7)=true := by rw [matchIndices_eq_F, ← WSlot7.cornersT_eq]; decide +kernel

private theorem indices (h : Nat) (hh : h<1750) : matchIndices WSlot7.corners projection7 h=true := by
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

theorem pure_from_joint (j : Nat) (h : jointChunk j=true) : (rpA.getD j []).all (fun c => boundedRowTest fcA WSlot7.value 1750 7 c (loPure 7))=true := by
  apply from_joint_slot 7 _ WSlot7.values WSlot7.corners projection7 (fun _ _ => rfl) indices (by rfl) (by decide +kernel) _ j h
  decide +kernel

#print axioms pure_from_joint
end ConvexUnfolding.SectionJ.Canonical.PureKeys.S7
