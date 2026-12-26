module

public import ConvexUnfolding.Nets.Canonical.Boxes
public import ConvexUnfolding.Nets.Canonical.RankX
public import ConvexUnfolding.Nets.Canonical.RankY

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sequential separation certificates 42 through 48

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

def skip42 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip42_safe : skip42.all (fun f => bList.contains f ||
    (candG.getD 42 (0, [])).2.contains f) = true := by decide +kernel

theorem walk42 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 42 (0, [])).1)
    0 boxesC.flatten skip42 = true := by decide +kernel

theorem separation42 : sepCheck (candG.getD 42 (0, [])).1 (candG.getD 42 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip42 (by decide +kernel) skip42_safe walk42

def skip43 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip43_safe : skip43.all (fun f => bList.contains f ||
    (candG.getD 43 (0, [])).2.contains f) = true := by decide +kernel

theorem walk43 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 43 (0, [])).1)
    0 boxesC.flatten skip43 = true := by decide +kernel

theorem separation43 : sepCheck (candG.getD 43 (0, [])).1 (candG.getD 43 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip43 (by decide +kernel) skip43_safe walk43

def skip44 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 173, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 223, 233, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278]

theorem skip44_safe : skip44.all (fun f => bList.contains f ||
    (candG.getD 44 (0, [])).2.contains f) = true := by decide +kernel

theorem walk44 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 44 (0, [])).1)
    0 boxesC.flatten skip44 = true := by decide +kernel

theorem separation44 : sepCheck (candG.getD 44 (0, [])).1 (candG.getD 44 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip44 (by decide +kernel) skip44_safe walk44

def skip45 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 173, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 223, 233, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278]

theorem skip45_safe : skip45.all (fun f => bList.contains f ||
    (candG.getD 45 (0, [])).2.contains f) = true := by decide +kernel

theorem walk45 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 45 (0, [])).1)
    0 boxesC.flatten skip45 = true := by decide +kernel

theorem separation45 : sepCheck (candG.getD 45 (0, [])).1 (candG.getD 45 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip45 (by decide +kernel) skip45_safe walk45

def skip46 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip46_safe : skip46.all (fun f => bList.contains f ||
    (candG.getD 46 (0, [])).2.contains f) = true := by decide +kernel

theorem walk46 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 46 (0, [])).1)
    0 boxesC.flatten skip46 = true := by decide +kernel

theorem separation46 : sepCheck (candG.getD 46 (0, [])).1 (candG.getD 46 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip46 (by decide +kernel) skip46_safe walk46

def skip47 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 176, 177, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 243, 244, 250, 251, 273, 274, 277]

theorem skip47_safe : skip47.all (fun f => bList.contains f ||
    (candG.getD 47 (0, [])).2.contains f) = true := by decide +kernel

theorem walk47 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 47 (0, [])).1)
    0 boxesC.flatten skip47 = true := by decide +kernel

theorem separation47 : sepCheck (candG.getD 47 (0, [])).1 (candG.getD 47 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip47 (by decide +kernel) skip47_safe walk47

def skip48 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 165, 168, 169, 170, 171, 173, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 223, 243, 244, 247, 248, 250, 251, 256, 261, 262, 263, 264, 273, 274, 277]

theorem skip48_safe : skip48.all (fun f => bList.contains f ||
    (candG.getD 48 (0, [])).2.contains f) = true := by decide +kernel

theorem walk48 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 48 (0, [])).1)
    0 boxesC.flatten skip48 = true := by decide +kernel

theorem separation48 : sepCheck (candG.getD 48 (0, [])).1 (candG.getD 48 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip48 (by decide +kernel) skip48_safe walk48

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.separation48
