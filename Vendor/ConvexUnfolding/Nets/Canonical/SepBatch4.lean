module

public import ConvexUnfolding.Nets.Canonical.Boxes
public import ConvexUnfolding.Nets.Canonical.RankX
public import ConvexUnfolding.Nets.Canonical.RankY

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sequential separation certificates 28 through 34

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

def skip28 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 152, 153, 159, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 220, 222, 223, 224, 232, 233, 236, 237, 238, 239, 240, 241, 242, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278, 279, 280, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 983, 989, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip28_safe : skip28.all (fun f => bList.contains f ||
    (candG.getD 28 (0, [])).2.contains f) = true := by decide +kernel

theorem walk28 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 28 (0, [])).1)
    0 boxesC.flatten skip28 = true := by decide +kernel

theorem separation28 : sepCheck (candG.getD 28 (0, [])).1 (candG.getD 28 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip28 (by decide +kernel) skip28_safe walk28

def skip29 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 223, 224, 232, 233, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278, 279, 280, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip29_safe : skip29.all (fun f => bList.contains f ||
    (candG.getD 29 (0, [])).2.contains f) = true := by decide +kernel

theorem walk29 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 29 (0, [])).1)
    0 boxesC.flatten skip29 = true := by decide +kernel

theorem separation29 : sepCheck (candG.getD 29 (0, [])).1 (candG.getD 29 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip29 (by decide +kernel) skip29_safe walk29

def skip30 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 223, 233, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip30_safe : skip30.all (fun f => bList.contains f ||
    (candG.getD 30 (0, [])).2.contains f) = true := by decide +kernel

theorem walk30 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 30 (0, [])).1)
    0 boxesC.flatten skip30 = true := by decide +kernel

theorem separation30 : sepCheck (candG.getD 30 (0, [])).1 (candG.getD 30 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip30 (by decide +kernel) skip30_safe walk30

def skip31 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 223, 224, 232, 233, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278, 279, 280, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip31_safe : skip31.all (fun f => bList.contains f ||
    (candG.getD 31 (0, [])).2.contains f) = true := by decide +kernel

theorem walk31 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 31 (0, [])).1)
    0 boxesC.flatten skip31 = true := by decide +kernel

theorem separation31 : sepCheck (candG.getD 31 (0, [])).1 (candG.getD 31 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip31 (by decide +kernel) skip31_safe walk31

def skip32 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 222, 223, 224, 232, 233, 243, 244, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 273, 274, 277, 278, 279, 280, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip32_safe : skip32.all (fun f => bList.contains f ||
    (candG.getD 32 (0, [])).2.contains f) = true := by decide +kernel

theorem walk32 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 32 (0, [])).1)
    0 boxesC.flatten skip32 = true := by decide +kernel

theorem separation32 : sepCheck (candG.getD 32 (0, [])).1 (candG.getD 32 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip32 (by decide +kernel) skip32_safe walk32

def skip33 : List Nat := [1, 8, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 152, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 184, 186, 187, 188, 189, 190, 223, 243, 244, 247, 248, 250, 251, 256, 261, 262, 263, 264, 273, 274, 277, 562, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 701, 982, 996, 997, 1002, 1003, 1004, 1005, 1008]

theorem skip33_safe : skip33.all (fun f => bList.contains f ||
    (candG.getD 33 (0, [])).2.contains f) = true := by decide +kernel

theorem walk33 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 33 (0, [])).1)
    0 boxesC.flatten skip33 = true := by decide +kernel

theorem separation33 : sepCheck (candG.getD 33 (0, [])).1 (candG.getD 33 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip33 (by decide +kernel) skip33_safe walk33

def skip34 : List Nat := [1, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 99, 100, 106, 107, 129, 130, 133, 140, 145, 146, 153, 159, 165, 168, 169, 170, 171, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 220, 222, 236, 237, 238, 239, 240, 241, 242, 243, 244, 250, 251, 273, 274, 277]

theorem skip34_safe : skip34.all (fun f => bList.contains f ||
    (candG.getD 34 (0, [])).2.contains f) = true := by decide +kernel

theorem walk34 : sepWalk (lk 64 boxesC (0, 0, 0, 0) (candG.getD 34 (0, [])).1)
    0 boxesC.flatten skip34 = true := by decide +kernel

theorem separation34 : sepCheck (candG.getD 34 (0, [])).1 (candG.getD 34 (0, [])).2 = true :=
  sepCheck_of_walk rankX rankY rankX_mono rankY_mono boxesC boxes_shape boxes_length boxes_fit
    _ _ skip34 (by decide +kernel) skip34_safe walk34

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.separation34
