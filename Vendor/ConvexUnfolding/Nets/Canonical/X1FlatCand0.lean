module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 0 (generated, kernel-checked)

Candidate cross pairs 0..89 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok0`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 0. -/
def candK0 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (1,0,1,[(0,0,0,2,false),(0,0,1,0,true)]), (1,2,2,[(0,0,0,2,false),(2,1,0,2,false)]), (1,3,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (1,4,1,[(0,0,0,2,false),(0,0,1,0,true)]), (1,5,1,[(0,0,0,2,false),(0,0,1,0,true)]), (1,6,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (1,7,1,[(0,0,0,2,false),(0,0,1,0,true)]), (1,8,1,[(1,2,0,1,false),(1,2,1,1,true)]), (1,9,1,[(1,1,1,0,true),(1,1,1,1,true),(1,1,1,2,false)]),
 (1,10,0,[]), (1,11,0,[]), (1,12,0,[]),
 (1,13,0,[]), (1,14,0,[]), (1,15,1,[(2,1,1,0,true),(2,1,1,1,true),(2,1,1,2,false)]),
 (1,16,0,[]), (1,17,0,[]), (1,18,0,[]),
 (1,19,0,[]), (1,20,0,[]), (1,22,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]),
 (1,23,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,28,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,29,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (1,30,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,31,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,34,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (1,36,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (1,37,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (1,41,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]),
 (1,47,0,[]), (1,48,0,[]), (1,49,0,[]),
 (1,50,0,[]), (1,51,0,[]), (1,52,0,[]),
 (1,53,0,[]), (1,54,0,[]), (1,55,0,[]),
 (1,56,0,[]), (1,57,0,[]), (1,58,0,[]),
 (1,59,0,[]), (1,60,0,[]), (1,61,0,[]),
 (1,62,0,[]), (1,63,0,[]), (1,64,0,[]),
 (1,65,0,[]), (1,66,0,[]), (1,67,0,[]),
 (1,68,0,[]), (1,69,0,[]), (1,70,0,[]),
 (1,71,0,[]), (1,72,0,[]), (1,73,0,[]),
 (1,74,0,[]), (1,75,0,[]), (1,76,0,[]),
 (1,77,0,[]), (1,78,0,[]), (1,79,0,[]),
 (1,80,0,[]), (1,81,0,[]), (1,82,0,[]),
 (1,83,0,[]), (1,84,0,[]), (1,85,0,[]),
 (1,86,0,[]), (1,87,0,[]), (1,88,0,[]),
 (1,89,0,[]), (1,90,0,[]), (1,91,0,[]),
 (1,92,0,[]), (1,93,0,[]), (1,94,0,[]),
 (1,95,0,[]), (1,96,0,[]), (1,97,0,[]),
 (1,98,0,[]), (1,101,0,[]), (1,102,0,[]),
 (1,103,0,[]), (1,104,0,[]), (1,105,0,[]),
 (1,108,0,[]), (1,109,0,[]), (1,110,0,[])
]

private theorem cand_ok0_p0 : (candK0.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p1 : ((candK0.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p2 : (((candK0.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p3 : ((((candK0.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p4 : (((((candK0.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p5 : ((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p6 : (((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p7 : ((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p8 : (((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p9 : ((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p10 : (((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p11 : ((((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p12 : (((((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p13 : ((((((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p14 : (((((((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p15 : ((((((((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p16 : (((((((((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok0_p17 : (((((((((((((((((candK0.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 0.** -/
theorem cand_ok0 : candK0.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok0_p0
    (FastTable.all_split _ _ 5 cand_ok0_p1
    (FastTable.all_split _ _ 5 cand_ok0_p2
    (FastTable.all_split _ _ 5 cand_ok0_p3
    (FastTable.all_split _ _ 5 cand_ok0_p4
    (FastTable.all_split _ _ 5 cand_ok0_p5
    (FastTable.all_split _ _ 5 cand_ok0_p6
    (FastTable.all_split _ _ 5 cand_ok0_p7
    (FastTable.all_split _ _ 5 cand_ok0_p8
    (FastTable.all_split _ _ 5 cand_ok0_p9
    (FastTable.all_split _ _ 5 cand_ok0_p10
    (FastTable.all_split _ _ 5 cand_ok0_p11
    (FastTable.all_split _ _ 5 cand_ok0_p12
    (FastTable.all_split _ _ 5 cand_ok0_p13
    (FastTable.all_split _ _ 5 cand_ok0_p14
    (FastTable.all_split _ _ 5 cand_ok0_p15
    (FastTable.all_split _ _ 5 cand_ok0_p16
    cand_ok0_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
