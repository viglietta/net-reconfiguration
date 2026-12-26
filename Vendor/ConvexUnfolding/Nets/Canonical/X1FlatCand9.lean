module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 9 (generated, kernel-checked)

Candidate cross pairs 810..899 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok9`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 9. -/
def candK9 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (140,34,1,[(0,1,0,0,false),(0,1,1,0,true)]), (140,36,0,[]), (140,37,0,[]),
 (140,41,0,[]), (140,47,0,[]), (140,48,0,[]),
 (140,49,0,[]), (140,50,0,[]), (140,51,0,[]),
 (140,52,0,[]), (140,53,0,[]), (140,54,0,[]),
 (140,55,0,[]), (140,56,0,[]), (140,57,0,[]),
 (140,58,0,[]), (140,59,0,[]), (140,60,0,[]),
 (140,61,0,[]), (140,62,0,[]), (140,63,0,[]),
 (140,64,0,[]), (140,65,0,[]), (140,66,0,[]),
 (140,67,0,[]), (140,68,0,[]), (140,69,0,[]),
 (140,70,0,[]), (140,71,0,[]), (140,72,0,[]),
 (140,73,0,[]), (140,74,0,[]), (140,75,0,[]),
 (140,76,0,[]), (140,77,0,[]), (140,78,0,[]),
 (140,79,0,[]), (140,80,0,[]), (140,81,0,[]),
 (140,82,0,[]), (140,83,0,[]), (140,84,0,[]),
 (140,85,0,[]), (140,86,0,[]), (140,87,0,[]),
 (140,88,0,[]), (140,89,0,[]), (140,90,0,[]),
 (140,91,0,[]), (140,92,0,[]), (140,93,0,[]),
 (140,94,0,[]), (140,95,0,[]), (140,96,0,[]),
 (140,97,0,[]), (140,98,0,[]), (140,101,0,[]),
 (140,102,0,[]), (140,103,0,[]), (140,104,0,[]),
 (140,105,0,[]), (140,108,0,[]), (140,109,0,[]),
 (140,110,0,[]), (140,111,0,[]), (140,112,0,[]),
 (140,113,0,[]), (140,114,0,[]), (140,115,0,[]),
 (140,116,0,[]), (140,117,0,[]), (140,118,0,[]),
 (140,119,0,[]), (140,120,0,[]), (140,121,0,[]),
 (140,122,0,[]), (140,123,0,[]), (140,124,0,[]),
 (140,125,0,[]), (140,126,0,[]), (140,127,0,[]),
 (140,128,0,[]), (140,131,0,[]), (140,132,0,[]),
 (140,134,0,[]), (140,135,0,[]), (140,136,0,[]),
 (140,137,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (140,139,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]), (140,141,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,0,false),(0,2,1,1,true)])
]

private theorem cand_ok9_p0 : (candK9.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p1 : ((candK9.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p2 : (((candK9.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p3 : ((((candK9.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p4 : (((((candK9.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p5 : ((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p6 : (((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p7 : ((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p8 : (((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p9 : ((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p10 : (((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p11 : ((((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p12 : (((((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p13 : ((((((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p14 : (((((((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p15 : ((((((((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p16 : (((((((((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok9_p17 : (((((((((((((((((candK9.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 9.** -/
theorem cand_ok9 : candK9.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok9_p0
    (FastTable.all_split _ _ 5 cand_ok9_p1
    (FastTable.all_split _ _ 5 cand_ok9_p2
    (FastTable.all_split _ _ 5 cand_ok9_p3
    (FastTable.all_split _ _ 5 cand_ok9_p4
    (FastTable.all_split _ _ 5 cand_ok9_p5
    (FastTable.all_split _ _ 5 cand_ok9_p6
    (FastTable.all_split _ _ 5 cand_ok9_p7
    (FastTable.all_split _ _ 5 cand_ok9_p8
    (FastTable.all_split _ _ 5 cand_ok9_p9
    (FastTable.all_split _ _ 5 cand_ok9_p10
    (FastTable.all_split _ _ 5 cand_ok9_p11
    (FastTable.all_split _ _ 5 cand_ok9_p12
    (FastTable.all_split _ _ 5 cand_ok9_p13
    (FastTable.all_split _ _ 5 cand_ok9_p14
    (FastTable.all_split _ _ 5 cand_ok9_p15
    (FastTable.all_split _ _ 5 cand_ok9_p16
    cand_ok9_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
