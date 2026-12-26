module
public import ConvexUnfolding.Nets.Canonical.WJointSlotSound
public import ConvexUnfolding.Nets.Canonical.WFieldA3
public import ConvexUnfolding.Nets.Canonical.WFieldA3T
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Exact row transfer for A velocity slot 3 on the common 939-name table.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys.S3
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def projection3 : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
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

private theorem indexAt0 : (List.range' 0 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt128 : (List.range' 128 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt256 : (List.range' 256 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt384 : (List.range' 384 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt512 : (List.range' 512 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt640 : (List.range' 640 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt768 : (List.range' 768 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt896 : (List.range' 896 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt1024 : (List.range' 1024 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt1152 : (List.range' 1152 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt1280 : (List.range' 1280 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt1408 : (List.range' 1408 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt1536 : (List.range' 1536 128).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel
private theorem indexAt1664 : (List.range' 1664 86).all (matchIndices WSlot3.corners projection3)=true := by rw [matchIndices_eq_F, ← WSlot3.cornersT_eq]; decide +kernel

private theorem indices (h : Nat) (hh : h<1750) : matchIndices WSlot3.corners projection3 h=true := by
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

theorem pure_from_joint (j : Nat) (h : jointChunk j=true) : (rpA.getD j []).all (fun c => boundedRowTest fcA WSlot3.value 1750 3 c (loPure 3))=true := by
  apply from_joint_slot 3 _ WSlot3.values WSlot3.corners projection3 (fun _ _ => rfl) indices (by rfl) (by decide +kernel) _ j h
  decide +kernel

#print axioms pure_from_joint
end ConvexUnfolding.SectionJ.Canonical.PureKeys.S3
