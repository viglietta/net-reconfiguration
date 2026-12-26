module
public import ConvexUnfolding.Nets.Canonical.WJointSlotSound
public import ConvexUnfolding.Nets.Canonical.WFieldA8
public import ConvexUnfolding.Nets.Canonical.WFieldA8T
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Exact row transfer for A velocity slot 8 on the common 939-name table.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys.S8
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def projection8 : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 0, 22, 23, 0, 0, 0, 0, 0, 24, 25],
  [26, 0, 27, 0, 28, 0, 29, 0, 0, 0, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51],
  [52, 53, 54, 55, 56, 57, 58, 0, 59, 60, 61, 62, 63, 64, 0, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 0],
  [81, 82, 0, 0, 0, 0, 0, 83, 84, 85, 0, 86, 0, 87, 0, 88, 0, 0, 0, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101],
  [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 0, 118, 119, 120, 121, 122, 123, 124, 125, 0, 0, 126, 127, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 129, 130, 131, 132, 133, 0, 0, 0, 134, 0, 135, 0, 136, 0, 137, 138, 139],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140, 0, 0],
  [0, 0, 0, 141, 142, 143, 0, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 0, 159, 160, 0, 0, 0, 0, 0, 161, 162],
  [163, 0, 164, 0, 165, 0, 166, 0, 0, 0, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188],
  [189, 190, 191, 192, 193, 194, 195, 0, 196, 197, 198, 199, 200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 201, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 202, 0, 0, 203, 204, 205, 206, 207, 0, 0, 0, 208, 0, 209, 0, 210, 0, 211, 212, 213, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 214, 0, 0, 0, 0, 0, 215],
  [0, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 0, 231, 232, 0, 0, 0, 0, 0, 233, 234, 235, 0, 236, 0, 237, 0],
  [238, 0, 0, 0, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266],
  [267, 0, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297],
  [298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329],
  [330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361],
  [362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393],
  [394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425],
  [426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457],
  [458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489],
  [490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521],
  [522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553],
  [554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 0]
]

private theorem indexAt0 : (List.range' 0 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt128 : (List.range' 128 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt256 : (List.range' 256 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt384 : (List.range' 384 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt512 : (List.range' 512 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt640 : (List.range' 640 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt768 : (List.range' 768 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt896 : (List.range' 896 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt1024 : (List.range' 1024 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt1152 : (List.range' 1152 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt1280 : (List.range' 1280 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt1408 : (List.range' 1408 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt1536 : (List.range' 1536 128).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel
private theorem indexAt1664 : (List.range' 1664 86).all (matchIndices WSlot8.corners projection8)=true := by rw [matchIndices_eq_F, ← WSlot8.cornersT_eq]; decide +kernel

private theorem indices (h : Nat) (hh : h<1750) : matchIndices WSlot8.corners projection8 h=true := by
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

theorem pure_from_joint (j : Nat) (h : jointChunk j=true) : (rpA.getD j []).all (fun c => boundedRowTest fcA WSlot8.value 1750 8 c (loPure 8))=true := by
  apply from_joint_slot 8 _ WSlot8.values WSlot8.corners projection8 (fun _ _ => rfl) indices (by rfl) (by decide +kernel) _ j h
  decide +kernel

#print axioms pure_from_joint
end ConvexUnfolding.SectionJ.Canonical.PureKeys.S8
