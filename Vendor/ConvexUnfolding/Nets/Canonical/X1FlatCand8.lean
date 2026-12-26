module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 8 (generated, kernel-checked)

Candidate cross pairs 720..809 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok8`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 8. -/
def candK8 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (46,9,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]), (46,15,1,[(2,0,0,1,false),(2,0,1,0,true)]), (46,36,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (46,37,1,[(0,0,0,2,false),(0,0,1,0,true)]), (46,41,1,[(0,0,0,2,false),(0,0,1,0,true)]), (46,78,0,[]),
 (99,78,0,[]), (100,78,0,[]), (106,29,0,[]),
 (106,34,1,[(1,1,0,0,false),(1,1,0,1,false),(1,1,0,2,true)]), (106,78,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true)]), (106,79,0,[]),
 (106,89,1,[(2,0,0,1,false),(2,0,1,0,true)]), (106,103,1,[(0,0,0,2,false),(0,0,1,0,true)]), (106,104,2,[(0,0,0,2,false),(2,1,0,2,false)]),
 (106,105,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (106,108,1,[(0,0,0,2,false),(0,0,1,0,true)]), (106,109,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (106,110,1,[(0,0,0,2,false),(0,0,1,0,true)]), (106,111,1,[(0,0,0,2,false),(0,0,1,0,true)]), (106,112,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (106,113,1,[(0,0,0,2,false),(0,0,1,0,true)]), (106,114,1,[(0,0,0,2,false),(0,0,1,0,true)]), (106,115,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (106,116,1,[(0,0,0,2,false),(0,0,1,0,true)]), (106,117,0,[]), (106,118,0,[]),
 (106,119,0,[]), (106,120,0,[]), (106,134,0,[]),
 (107,29,0,[]), (107,34,0,[]), (107,78,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true)]),
 (107,79,0,[]), (107,89,1,[(2,0,0,1,false),(2,0,1,0,true)]), (107,103,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (107,104,1,[(0,0,0,2,false),(0,0,1,0,true)]), (107,105,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (107,108,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (107,109,1,[(0,0,0,2,false),(0,0,1,0,true)]), (107,110,1,[(0,0,0,2,false),(0,0,1,0,true)]), (107,111,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (107,112,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (107,113,1,[(0,0,0,2,false),(0,0,1,0,true)]), (107,114,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (107,115,1,[(0,0,0,2,false),(0,0,1,0,true)]), (107,116,1,[(0,0,0,2,false),(0,0,1,0,true)]), (107,117,0,[]),
 (107,118,0,[]), (107,119,0,[]), (107,120,0,[]),
 (107,134,0,[]), (129,78,0,[]), (130,78,0,[]),
 (133,29,0,[]), (133,34,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true)]), (133,79,0,[]),
 (133,103,0,[]), (133,104,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,2,true)]), (133,112,0,[]),
 (133,117,0,[]), (133,118,0,[]), (133,119,0,[]),
 (133,120,0,[]), (140,0,1,[(0,0,0,2,false),(0,0,1,0,true)]), (140,2,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (140,3,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (140,4,1,[(0,0,0,2,false),(0,0,1,0,true)]), (140,5,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (140,6,1,[(0,0,0,2,false),(0,0,1,0,true)]), (140,7,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (140,8,1,[(1,1,0,1,false),(1,1,1,0,true)]),
 (140,9,0,[]), (140,10,0,[]), (140,11,0,[]),
 (140,12,0,[]), (140,13,0,[]), (140,14,0,[]),
 (140,15,0,[]), (140,16,0,[]), (140,17,0,[]),
 (140,18,0,[]), (140,19,0,[]), (140,20,0,[]),
 (140,22,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true)]), (140,23,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true)]), (140,28,1,[(0,1,0,0,false),(0,1,1,0,true)]),
 (140,29,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true)]), (140,30,1,[(0,1,0,0,false),(0,1,1,0,true)]), (140,31,1,[(0,1,0,0,false),(0,1,1,0,true)])
]

private theorem cand_ok8_p0 : (candK8.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p1 : ((candK8.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p2 : (((candK8.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p3 : ((((candK8.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p4 : (((((candK8.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p5 : ((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p6 : (((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p7 : ((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p8 : (((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p9 : ((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p10 : (((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p11 : ((((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p12 : (((((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p13 : ((((((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p14 : (((((((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p15 : ((((((((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p16 : (((((((((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok8_p17 : (((((((((((((((((candK8.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 8.** -/
theorem cand_ok8 : candK8.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok8_p0
    (FastTable.all_split _ _ 5 cand_ok8_p1
    (FastTable.all_split _ _ 5 cand_ok8_p2
    (FastTable.all_split _ _ 5 cand_ok8_p3
    (FastTable.all_split _ _ 5 cand_ok8_p4
    (FastTable.all_split _ _ 5 cand_ok8_p5
    (FastTable.all_split _ _ 5 cand_ok8_p6
    (FastTable.all_split _ _ 5 cand_ok8_p7
    (FastTable.all_split _ _ 5 cand_ok8_p8
    (FastTable.all_split _ _ 5 cand_ok8_p9
    (FastTable.all_split _ _ 5 cand_ok8_p10
    (FastTable.all_split _ _ 5 cand_ok8_p11
    (FastTable.all_split _ _ 5 cand_ok8_p12
    (FastTable.all_split _ _ 5 cand_ok8_p13
    (FastTable.all_split _ _ 5 cand_ok8_p14
    (FastTable.all_split _ _ 5 cand_ok8_p15
    (FastTable.all_split _ _ 5 cand_ok8_p16
    cand_ok8_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
