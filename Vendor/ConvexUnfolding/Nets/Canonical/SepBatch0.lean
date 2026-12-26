module

public import ConvexUnfolding.Nets.Canonical.Boxes
public import ConvexUnfolding.Nets.Canonical.RankX
public import ConvexUnfolding.Nets.Canonical.RankY

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sequential separation certificates 0 through 6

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

def skip0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 281, 286, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip0_safe : skip0.all (fun f => bList.contains f ||
    (candG.getD 0 (0, [])).2.contains f) = true := by decide +kernel

theorem walk0 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 0 (0, [])).1)
    0 boxesC.flatten skip0 = true := by decide +kernel

theorem separation0 : sepCheck (candG.getD 0 (0, [])).1 (candG.getD 0 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip0 (by decide +kernel) skip0_safe walk0

def skip1 : List Nat := [1, 2, 8, 9, 15, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 78, 79, 80, 88, 89, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 135, 136, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip1_safe : skip1.all (fun f => bList.contains f ||
    (candG.getD 1 (0, [])).2.contains f) = true := by decide +kernel

theorem walk1 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 1 (0, [])).1)
    0 boxesC.flatten skip1 = true := by decide +kernel

theorem separation1 : sepCheck (candG.getD 1 (0, [])).1 (candG.getD 1 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip1 (by decide +kernel) skip1_safe walk1

def skip2 : List Nat := [1, 8, 9, 15, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 76, 78, 79, 80, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 135, 136, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip2_safe : skip2.all (fun f => bList.contains f ||
    (candG.getD 2 (0, [])).2.contains f) = true := by decide +kernel

theorem walk2 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 2 (0, [])).1)
    0 boxesC.flatten skip2 = true := by decide +kernel

theorem separation2 : sepCheck (candG.getD 2 (0, [])).1 (candG.getD 2 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip2 (by decide +kernel) skip2_safe walk2

def skip3 : List Nat := [1, 8, 9, 15, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 76, 78, 79, 80, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 135, 136, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip3_safe : skip3.all (fun f => bList.contains f ||
    (candG.getD 3 (0, [])).2.contains f) = true := by decide +kernel

theorem walk3 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 3 (0, [])).1)
    0 boxesC.flatten skip3 = true := by decide +kernel

theorem separation3 : sepCheck (candG.getD 3 (0, [])).1 (candG.getD 3 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip3 (by decide +kernel) skip3_safe walk3

def skip4 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 79, 80, 88, 89, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 135, 136, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip4_safe : skip4.all (fun f => bList.contains f ||
    (candG.getD 4 (0, [])).2.contains f) = true := by decide +kernel

theorem walk4 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 4 (0, [])).1)
    0 boxesC.flatten skip4 = true := by decide +kernel

theorem separation4 : sepCheck (candG.getD 4 (0, [])).1 (candG.getD 4 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip4 (by decide +kernel) skip4_safe walk4

def skip5 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 79, 89, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip5_safe : skip5.all (fun f => bList.contains f ||
    (candG.getD 5 (0, [])).2.contains f) = true := by decide +kernel

theorem walk5 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 5 (0, [])).1)
    0 boxesC.flatten skip5 = true := by decide +kernel

theorem separation5 : sepCheck (candG.getD 5 (0, [])).1 (candG.getD 5 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip5 (by decide +kernel) skip5_safe walk5

def skip6 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 79, 80, 88, 89, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 135, 136, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip6_safe : skip6.all (fun f => bList.contains f ||
    (candG.getD 6 (0, [])).2.contains f) = true := by decide +kernel

theorem walk6 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 6 (0, [])).1)
    0 boxesC.flatten skip6 = true := by decide +kernel

theorem separation6 : sepCheck (candG.getD 6 (0, [])).1 (candG.getD 6 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip6 (by decide +kernel) skip6_safe walk6

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.separation6
