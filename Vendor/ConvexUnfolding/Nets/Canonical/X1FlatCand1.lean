module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 1 (generated, kernel-checked)

Candidate cross pairs 90..179 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok1`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 1. -/
def candK1 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (1,111,0,[]), (1,112,0,[]), (1,113,0,[]),
 (1,114,0,[]), (1,115,0,[]), (1,116,0,[]),
 (1,117,0,[]), (1,118,0,[]), (1,119,0,[]),
 (1,120,0,[]), (1,121,0,[]), (1,122,0,[]),
 (1,123,0,[]), (1,124,0,[]), (1,125,0,[]),
 (1,126,0,[]), (1,127,0,[]), (1,128,0,[]),
 (1,131,0,[]), (1,132,0,[]), (1,134,0,[]),
 (1,135,0,[]), (1,136,0,[]), (1,137,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (1,139,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]), (1,152,1,[(2,2,0,1,false),(2,2,1,0,false),(2,2,1,2,true)]), (1,166,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (1,167,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (1,172,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (1,173,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (1,174,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (1,175,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (1,178,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (1,281,0,[]), (1,286,1,[(2,0,0,0,true),(2,0,0,1,false),(2,0,0,2,false),(2,0,1,1,false)]), (1,562,1,[(1,2,0,1,false),(1,2,1,1,true)]),
 (1,570,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (1,571,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (1,572,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (1,573,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,574,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (1,575,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]),
 (1,576,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (1,577,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,578,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]),
 (1,579,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,580,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,581,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (1,582,1,[(0,2,0,0,false),(0,2,1,1,true)]), (1,701,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (1,982,1,[(1,2,0,0,false),(1,2,0,2,true),(1,2,1,0,false),(1,2,1,2,true)]),
 (1,996,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (1,997,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (1,1002,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (1,1003,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (1,1004,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (1,1005,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (1,1008,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (21,2,1,[(2,1,0,1,false),(2,1,1,1,true)]), (21,8,1,[(1,0,0,1,false),(1,0,1,2,true)]),
 (21,9,1,[(1,1,0,0,false),(1,1,0,2,true),(1,1,1,1,true)]), (21,15,1,[(2,1,0,1,false),(2,1,1,1,true)]), (21,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (21,23,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,28,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,29,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (21,30,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,31,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,34,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (21,36,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]), (21,37,1,[(0,1,0,2,false),(0,1,1,1,true)]), (21,41,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (21,78,0,[]), (21,79,0,[]), (21,80,0,[]),
 (21,88,0,[]), (21,89,0,[]), (21,103,0,[]),
 (21,104,0,[]), (21,105,0,[]), (21,108,0,[]),
 (21,109,0,[]), (21,110,0,[]), (21,111,0,[]),
 (21,112,0,[]), (21,113,0,[]), (21,114,0,[]),
 (21,115,0,[]), (21,116,0,[]), (21,117,0,[])
]

private theorem cand_ok1_p0 : (candK1.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p1 : ((candK1.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p2 : (((candK1.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p3 : ((((candK1.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p4 : (((((candK1.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p5 : ((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p6 : (((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p7 : ((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p8 : (((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p9 : ((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p10 : (((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p11 : ((((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p12 : (((((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p13 : ((((((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p14 : (((((((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p15 : ((((((((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p16 : (((((((((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok1_p17 : (((((((((((((((((candK1.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 1.** -/
theorem cand_ok1 : candK1.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok1_p0
    (FastTable.all_split _ _ 5 cand_ok1_p1
    (FastTable.all_split _ _ 5 cand_ok1_p2
    (FastTable.all_split _ _ 5 cand_ok1_p3
    (FastTable.all_split _ _ 5 cand_ok1_p4
    (FastTable.all_split _ _ 5 cand_ok1_p5
    (FastTable.all_split _ _ 5 cand_ok1_p6
    (FastTable.all_split _ _ 5 cand_ok1_p7
    (FastTable.all_split _ _ 5 cand_ok1_p8
    (FastTable.all_split _ _ 5 cand_ok1_p9
    (FastTable.all_split _ _ 5 cand_ok1_p10
    (FastTable.all_split _ _ 5 cand_ok1_p11
    (FastTable.all_split _ _ 5 cand_ok1_p12
    (FastTable.all_split _ _ 5 cand_ok1_p13
    (FastTable.all_split _ _ 5 cand_ok1_p14
    (FastTable.all_split _ _ 5 cand_ok1_p15
    (FastTable.all_split _ _ 5 cand_ok1_p16
    cand_ok1_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
