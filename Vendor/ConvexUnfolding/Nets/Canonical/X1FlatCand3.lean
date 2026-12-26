module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 3 (generated, kernel-checked)

Candidate cross pairs 270..359 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok3`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 3. -/
def candK3 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (24,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (24,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (24,572,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (24,573,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (24,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (24,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (24,577,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (24,579,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,580,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,581,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (24,582,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,701,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (24,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]),
 (24,996,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,997,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,1002,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (24,1003,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,1005,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (24,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (25,8,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (25,9,0,[]),
 (25,15,0,[]), (25,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (25,23,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (25,28,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,29,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,30,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (25,31,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,34,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,37,0,[]),
 (25,41,1,[(2,2,0,0,true),(2,2,0,1,false),(2,2,0,2,false)]), (25,76,1,[(1,2,0,0,false),(1,2,0,2,true),(1,2,1,0,false),(1,2,1,2,true)]), (25,78,1,[(2,2,0,1,false),(2,2,1,0,false),(2,2,1,2,true)]),
 (25,79,0,[]), (25,80,0,[]), (25,88,0,[]),
 (25,89,0,[]), (25,92,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (25,93,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (25,94,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (25,95,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (25,96,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (25,97,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (25,98,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (25,103,0,[]),
 (25,104,0,[]), (25,105,0,[]), (25,108,0,[]),
 (25,109,0,[]), (25,110,0,[]), (25,111,0,[]),
 (25,112,0,[]), (25,113,0,[]), (25,114,0,[]),
 (25,115,0,[]), (25,116,0,[]), (25,117,0,[]),
 (25,118,0,[]), (25,119,0,[]), (25,120,0,[]),
 (25,134,0,[]), (25,135,0,[]), (25,136,0,[]),
 (25,152,1,[(2,0,0,1,false),(2,0,1,0,true)]), (25,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (25,167,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (25,172,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (25,173,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (25,174,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (25,175,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (25,178,1,[(0,0,0,2,false),(0,0,1,0,true)]), (25,562,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]),
 (25,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (25,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (25,572,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (25,573,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (25,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (25,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (25,577,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (25,579,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,580,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,581,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (25,582,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (25,701,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (25,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)])
]

private theorem cand_ok3_p0 : (candK3.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p1 : ((candK3.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p2 : (((candK3.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p3 : ((((candK3.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p4 : (((((candK3.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p5 : ((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p6 : (((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p7 : ((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p8 : (((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p9 : ((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p10 : (((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p11 : ((((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p12 : (((((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p13 : ((((((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p14 : (((((((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p15 : ((((((((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p16 : (((((((((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok3_p17 : (((((((((((((((((candK3.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 3.** -/
theorem cand_ok3 : candK3.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok3_p0
    (FastTable.all_split _ _ 5 cand_ok3_p1
    (FastTable.all_split _ _ 5 cand_ok3_p2
    (FastTable.all_split _ _ 5 cand_ok3_p3
    (FastTable.all_split _ _ 5 cand_ok3_p4
    (FastTable.all_split _ _ 5 cand_ok3_p5
    (FastTable.all_split _ _ 5 cand_ok3_p6
    (FastTable.all_split _ _ 5 cand_ok3_p7
    (FastTable.all_split _ _ 5 cand_ok3_p8
    (FastTable.all_split _ _ 5 cand_ok3_p9
    (FastTable.all_split _ _ 5 cand_ok3_p10
    (FastTable.all_split _ _ 5 cand_ok3_p11
    (FastTable.all_split _ _ 5 cand_ok3_p12
    (FastTable.all_split _ _ 5 cand_ok3_p13
    (FastTable.all_split _ _ 5 cand_ok3_p14
    (FastTable.all_split _ _ 5 cand_ok3_p15
    (FastTable.all_split _ _ 5 cand_ok3_p16
    cand_ok3_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
