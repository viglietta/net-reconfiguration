module

public import ConvexUnfolding.Nets.Canonical.Boxes
public import ConvexUnfolding.Nets.Canonical.RankX
public import ConvexUnfolding.Nets.Canonical.RankY

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sequential separation certificates 14 through 20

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

def skip14 : List Nat := [1, 2, 9, 15, 21, 24, 25, 26, 27, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip14_safe : skip14.all (fun f => bList.contains f ||
    (candG.getD 14 (0, [])).2.contains f) = true := by decide +kernel

theorem walk14 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 14 (0, [])).1)
    0 boxesC.flatten skip14 = true := by decide +kernel

theorem separation14 : sepCheck (candG.getD 14 (0, [])).1 (candG.getD 14 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip14 (by decide +kernel) skip14_safe walk14

def skip15 : List Nat := [1, 2, 9, 15, 21, 24, 25, 26, 27, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip15_safe : skip15.all (fun f => bList.contains f ||
    (candG.getD 15 (0, [])).2.contains f) = true := by decide +kernel

theorem walk15 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 15 (0, [])).1)
    0 boxesC.flatten skip15 = true := by decide +kernel

theorem separation15 : sepCheck (candG.getD 15 (0, [])).1 (candG.getD 15 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip15 (by decide +kernel) skip15_safe walk15

def skip16 : List Nat := [1, 2, 9, 15, 21, 24, 25, 26, 27, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip16_safe : skip16.all (fun f => bList.contains f ||
    (candG.getD 16 (0, [])).2.contains f) = true := by decide +kernel

theorem walk16 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 16 (0, [])).1)
    0 boxesC.flatten skip16 = true := by decide +kernel

theorem separation16 : sepCheck (candG.getD 16 (0, [])).1 (candG.getD 16 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip16 (by decide +kernel) skip16_safe walk16

def skip17 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip17_safe : skip17.all (fun f => bList.contains f ||
    (candG.getD 17 (0, [])).2.contains f) = true := by decide +kernel

theorem walk17 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 17 (0, [])).1)
    0 boxesC.flatten skip17 = true := by decide +kernel

theorem separation17 : sepCheck (candG.getD 17 (0, [])).1 (candG.getD 17 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip17 (by decide +kernel) skip17_safe walk17

def skip18 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip18_safe : skip18.all (fun f => bList.contains f ||
    (candG.getD 18 (0, [])).2.contains f) = true := by decide +kernel

theorem walk18 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 18 (0, [])).1)
    0 boxesC.flatten skip18 = true := by decide +kernel

theorem separation18 : sepCheck (candG.getD 18 (0, [])).1 (candG.getD 18 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip18 (by decide +kernel) skip18_safe walk18

def skip19 : List Nat := [1, 21, 24, 25, 26, 27, 29, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 79, 89, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip19_safe : skip19.all (fun f => bList.contains f ||
    (candG.getD 19 (0, [])).2.contains f) = true := by decide +kernel

theorem walk19 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 19 (0, [])).1)
    0 boxesC.flatten skip19 = true := by decide +kernel

theorem separation19 : sepCheck (candG.getD 19 (0, [])).1 (candG.getD 19 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip19 (by decide +kernel) skip19_safe walk19

def skip20 : List Nat := [1, 21, 24, 25, 26, 27, 29, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 78, 79, 89, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 129, 130, 133, 134, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 243, 244, 250, 251, 273, 274, 277]

theorem skip20_safe : skip20.all (fun f => bList.contains f ||
    (candG.getD 20 (0, [])).2.contains f) = true := by decide +kernel

theorem walk20 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 20 (0, [])).1)
    0 boxesC.flatten skip20 = true := by decide +kernel

theorem separation20 : sepCheck (candG.getD 20 (0, [])).1 (candG.getD 20 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip20 (by decide +kernel) skip20_safe walk20

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.separation20
