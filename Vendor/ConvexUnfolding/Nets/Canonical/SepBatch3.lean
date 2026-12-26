module

public import ConvexUnfolding.Nets.Canonical.Boxes
public import ConvexUnfolding.Nets.Canonical.RankX
public import ConvexUnfolding.Nets.Canonical.RankY

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sequential separation certificates 21 through 27

Generated from inherited fixed-layout literals.
All claimed facts are checked in the kernel or derived from checked data.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

def skip21 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip21_safe : skip21.all (fun f => bList.contains f ||
    (candG.getD 21 (0, [])).2.contains f) = true := by decide +kernel

theorem walk21 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 21 (0, [])).1)
    0 boxesC.flatten skip21 = true := by decide +kernel

theorem separation21 : sepCheck (candG.getD 21 (0, [])).1 (candG.getD 21 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip21 (by decide +kernel) skip21_safe walk21

def skip22 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip22_safe : skip22.all (fun f => bList.contains f ||
    (candG.getD 22 (0, [])).2.contains f) = true := by decide +kernel

theorem walk22 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 22 (0, [])).1)
    0 boxesC.flatten skip22 = true := by decide +kernel

theorem separation22 : sepCheck (candG.getD 22 (0, [])).1 (candG.getD 22 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip22 (by decide +kernel) skip22_safe walk22

def skip23 : List Nat := [1, 21, 24, 25, 26, 27, 29, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 79, 99, 100, 103, 104, 106, 107, 112, 117, 118, 119, 120, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip23_safe : skip23.all (fun f => bList.contains f ||
    (candG.getD 23 (0, [])).2.contains f) = true := by decide +kernel

theorem walk23 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 23 (0, [])).1)
    0 boxesC.flatten skip23 = true := by decide +kernel

theorem separation23 : sepCheck (candG.getD 23 (0, [])).1 (candG.getD 23 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip23 (by decide +kernel) skip23_safe walk23

def skip24 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 286, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 974, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip24_safe : skip24.all (fun f => bList.contains f ||
    (candG.getD 24 (0, [])).2.contains f) = true := by decide +kernel

theorem walk24 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 24 (0, [])).1)
    0 boxesC.flatten skip24 = true := by decide +kernel

theorem separation24 : sepCheck (candG.getD 24 (0, [])).1 (candG.getD 24 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip24 (by decide +kernel) skip24_safe walk24

def skip25 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 286, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 974, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip25_safe : skip25.all (fun f => bList.contains f ||
    (candG.getD 25 (0, [])).2.contains f) = true := by decide +kernel

theorem walk25 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 25 (0, [])).1)
    0 boxesC.flatten skip25 = true := by decide +kernel

theorem separation25 : sepCheck (candG.getD 25 (0, [])).1 (candG.getD 25 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip25 (by decide +kernel) skip25_safe walk25

def skip26 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 152, 153, 159, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 222, 223, 224, 232, 233, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278, 279, 280, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip26_safe : skip26.all (fun f => bList.contains f ||
    (candG.getD 26 (0, [])).2.contains f) = true := by decide +kernel

theorem walk26 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 26 (0, [])).1)
    0 boxesC.flatten skip26 = true := by decide +kernel

theorem separation26 : sepCheck (candG.getD 26 (0, [])).1 (candG.getD 26 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip26 (by decide +kernel) skip26_safe walk26

def skip27 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 152, 153, 159, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 220, 222, 223, 224, 232, 233, 236, 237, 238, 239, 240, 241, 242, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278, 279, 280, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 983, 989, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip27_safe : skip27.all (fun f => bList.contains f ||
    (candG.getD 27 (0, [])).2.contains f) = true := by decide +kernel

theorem walk27 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 27 (0, [])).1)
    0 boxesC.flatten skip27 = true := by decide +kernel

theorem separation27 : sepCheck (candG.getD 27 (0, [])).1 (candG.getD 27 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip27 (by decide +kernel) skip27_safe walk27

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.separation27
