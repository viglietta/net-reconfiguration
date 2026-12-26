module

public import ConvexUnfolding.Nets.Canonical.Boxes
public import ConvexUnfolding.Nets.Canonical.RankX
public import ConvexUnfolding.Nets.Canonical.RankY

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sequential separation certificates 35 through 41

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

def skip35 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 153, 159, 165, 168, 169, 170, 171, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip35_safe : skip35.all (fun f => bList.contains f ||
    (candG.getD 35 (0, [])).2.contains f) = true := by decide +kernel

theorem walk35 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 35 (0, [])).1)
    0 boxesC.flatten skip35 = true := by decide +kernel

theorem separation35 : sepCheck (candG.getD 35 (0, [])).1 (candG.getD 35 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip35 (by decide +kernel) skip35_safe walk35

def skip36 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 153, 159, 165, 168, 169, 170, 171, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip36_safe : skip36.all (fun f => bList.contains f ||
    (candG.getD 36 (0, [])).2.contains f) = true := by decide +kernel

theorem walk36 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 36 (0, [])).1)
    0 boxesC.flatten skip36 = true := by decide +kernel

theorem separation36 : sepCheck (candG.getD 36 (0, [])).1 (candG.getD 36 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip36 (by decide +kernel) skip36_safe walk36

def skip37 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 153, 159, 165, 168, 169, 170, 171, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip37_safe : skip37.all (fun f => bList.contains f ||
    (candG.getD 37 (0, [])).2.contains f) = true := by decide +kernel

theorem walk37 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 37 (0, [])).1)
    0 boxesC.flatten skip37 = true := by decide +kernel

theorem separation37 : sepCheck (candG.getD 37 (0, [])).1 (candG.getD 37 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip37 (by decide +kernel) skip37_safe walk37

def skip38 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 153, 159, 165, 168, 169, 170, 171, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip38_safe : skip38.all (fun f => bList.contains f ||
    (candG.getD 38 (0, [])).2.contains f) = true := by decide +kernel

theorem walk38 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 38 (0, [])).1)
    0 boxesC.flatten skip38 = true := by decide +kernel

theorem separation38 : sepCheck (candG.getD 38 (0, [])).1 (candG.getD 38 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip38 (by decide +kernel) skip38_safe walk38

def skip39 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 153, 159, 165, 168, 169, 170, 171, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip39_safe : skip39.all (fun f => bList.contains f ||
    (candG.getD 39 (0, [])).2.contains f) = true := by decide +kernel

theorem walk39 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 39 (0, [])).1)
    0 boxesC.flatten skip39 = true := by decide +kernel

theorem separation39 : sepCheck (candG.getD 39 (0, [])).1 (candG.getD 39 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip39 (by decide +kernel) skip39_safe walk39

def skip40 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 153, 159, 165, 168, 169, 170, 171, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip40_safe : skip40.all (fun f => bList.contains f ||
    (candG.getD 40 (0, [])).2.contains f) = true := by decide +kernel

theorem walk40 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 40 (0, [])).1)
    0 boxesC.flatten skip40 = true := by decide +kernel

theorem separation40 : sepCheck (candG.getD 40 (0, [])).1 (candG.getD 40 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip40 (by decide +kernel) skip40_safe walk40

def skip41 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 153, 159, 165, 168, 169, 170, 171, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip41_safe : skip41.all (fun f => bList.contains f ||
    (candG.getD 41 (0, [])).2.contains f) = true := by decide +kernel

theorem walk41 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 41 (0, [])).1)
    0 boxesC.flatten skip41 = true := by decide +kernel

theorem separation41 : sepCheck (candG.getD 41 (0, [])).1 (candG.getD 41 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip41 (by decide +kernel) skip41_safe walk41

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.separation41
