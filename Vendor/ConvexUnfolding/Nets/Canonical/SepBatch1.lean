module

public import ConvexUnfolding.Nets.Canonical.Boxes
public import ConvexUnfolding.Nets.Canonical.RankX
public import ConvexUnfolding.Nets.Canonical.RankY

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sequential separation certificates 7 through 13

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

def skip7 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 79, 80, 88, 89, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 135, 136, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip7_safe : skip7.all (fun f => bList.contains f ||
    (candG.getD 7 (0, [])).2.contains f) = true := by decide +kernel

theorem walk7 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 7 (0, [])).1)
    0 boxesC.flatten skip7 = true := by decide +kernel

theorem separation7 : sepCheck (candG.getD 7 (0, [])).1 (candG.getD 7 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip7 (by decide +kernel) skip7_safe walk7

def skip8 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 79, 99, 100, 103, 104, 106, 107, 112, 117, 118, 119, 120, 129, 130, 133, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip8_safe : skip8.all (fun f => bList.contains f ||
    (candG.getD 8 (0, [])).2.contains f) = true := by decide +kernel

theorem walk8 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 8 (0, [])).1)
    0 boxesC.flatten skip8 = true := by decide +kernel

theorem separation8 : sepCheck (candG.getD 8 (0, [])).1 (candG.getD 8 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip8 (by decide +kernel) skip8_safe walk8

def skip9 : List Nat := [1, 2, 9, 15, 21, 24, 25, 26, 27, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 76, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip9_safe : skip9.all (fun f => bList.contains f ||
    (candG.getD 9 (0, [])).2.contains f) = true := by decide +kernel

theorem walk9 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 9 (0, [])).1)
    0 boxesC.flatten skip9 = true := by decide +kernel

theorem separation9 : sepCheck (candG.getD 9 (0, [])).1 (candG.getD 9 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip9 (by decide +kernel) skip9_safe walk9

def skip10 : List Nat := [1, 2, 9, 15, 21, 24, 25, 26, 27, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip10_safe : skip10.all (fun f => bList.contains f ||
    (candG.getD 10 (0, [])).2.contains f) = true := by decide +kernel

theorem walk10 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 10 (0, [])).1)
    0 boxesC.flatten skip10 = true := by decide +kernel

theorem separation10 : sepCheck (candG.getD 10 (0, [])).1 (candG.getD 10 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip10 (by decide +kernel) skip10_safe walk10

def skip11 : List Nat := [1, 2, 9, 15, 21, 24, 25, 26, 27, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip11_safe : skip11.all (fun f => bList.contains f ||
    (candG.getD 11 (0, [])).2.contains f) = true := by decide +kernel

theorem walk11 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 11 (0, [])).1)
    0 boxesC.flatten skip11 = true := by decide +kernel

theorem separation11 : sepCheck (candG.getD 11 (0, [])).1 (candG.getD 11 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip11 (by decide +kernel) skip11_safe walk11

def skip12 : List Nat := [1, 2, 9, 15, 21, 24, 25, 26, 27, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip12_safe : skip12.all (fun f => bList.contains f ||
    (candG.getD 12 (0, [])).2.contains f) = true := by decide +kernel

theorem walk12 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 12 (0, [])).1)
    0 boxesC.flatten skip12 = true := by decide +kernel

theorem separation12 : sepCheck (candG.getD 12 (0, [])).1 (candG.getD 12 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip12 (by decide +kernel) skip12_safe walk12

def skip13 : List Nat := [1, 2, 9, 15, 21, 24, 25, 26, 27, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip13_safe : skip13.all (fun f => bList.contains f ||
    (candG.getD 13 (0, [])).2.contains f) = true := by decide +kernel

theorem walk13 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 13 (0, [])).1)
    0 boxesC.flatten skip13 = true := by decide +kernel

theorem separation13 : sepCheck (candG.getD 13 (0, [])).1 (candG.getD 13 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip13 (by decide +kernel) skip13_safe walk13

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.separation13
