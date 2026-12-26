module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 2 (generated, kernel-checked)

Candidate cross pairs 180..269 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok2`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 2. -/
def candK2 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (21,118,0,[]), (21,119,0,[]), (21,120,0,[]),
 (21,134,0,[]), (21,135,0,[]), (21,136,0,[]),
 (21,152,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (21,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,167,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (21,172,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,173,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,174,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (21,175,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,178,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,562,1,[(1,0,0,1,false),(1,0,1,2,true)]),
 (21,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (21,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (21,572,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (21,573,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (21,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (21,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (21,577,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (21,579,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,580,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,581,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (21,582,1,[(0,0,0,0,false),(0,0,1,2,true)]), (21,701,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (21,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]),
 (21,996,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,997,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,1002,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (21,1003,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (21,1005,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (21,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,8,1,[(1,0,0,1,false),(1,0,1,2,true)]), (24,9,0,[]),
 (24,15,0,[]), (24,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (24,23,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (24,28,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,29,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,30,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (24,31,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,34,1,[(0,0,0,0,false),(0,0,1,2,true)]), (24,37,0,[]),
 (24,41,1,[(2,1,0,0,true),(2,1,0,1,false),(2,1,0,2,false)]), (24,76,1,[(1,1,0,0,false),(1,1,0,2,true),(1,1,1,1,true)]), (24,78,2,[(2,1,0,1,false),(1,2,0,1,false)]),
 (24,79,0,[]), (24,80,0,[]), (24,88,0,[]),
 (24,89,1,[(2,2,1,0,false),(2,2,1,1,true),(2,2,1,2,true)]), (24,92,1,[(0,1,0,2,false),(0,1,1,1,true)]), (24,93,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]),
 (24,94,1,[(0,1,0,2,false),(0,1,1,1,true)]), (24,95,1,[(0,1,0,2,false),(0,1,1,1,true)]), (24,96,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (24,97,1,[(0,1,0,2,false),(0,1,1,1,true)]), (24,98,1,[(0,1,0,2,false),(0,1,1,1,true)]), (24,103,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (24,104,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (24,105,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (24,108,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]),
 (24,109,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (24,110,1,[(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (24,111,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]),
 (24,112,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (24,113,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (24,114,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]),
 (24,115,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (24,116,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (24,117,0,[]),
 (24,118,0,[]), (24,119,0,[]), (24,120,0,[]),
 (24,134,0,[]), (24,135,0,[]), (24,136,0,[]),
 (24,152,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (24,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,167,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (24,172,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,173,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,174,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (24,175,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,178,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (24,562,1,[(1,0,0,1,false),(1,0,1,2,true)])
]

private theorem cand_ok2_p0 : (candK2.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p1 : ((candK2.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p2 : (((candK2.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p3 : ((((candK2.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p4 : (((((candK2.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p5 : ((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p6 : (((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p7 : ((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p8 : (((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p9 : ((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p10 : (((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p11 : ((((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p12 : (((((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p13 : ((((((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p14 : (((((((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p15 : ((((((((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p16 : (((((((((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok2_p17 : (((((((((((((((((candK2.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 2.** -/
theorem cand_ok2 : candK2.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok2_p0
    (FastTable.all_split _ _ 5 cand_ok2_p1
    (FastTable.all_split _ _ 5 cand_ok2_p2
    (FastTable.all_split _ _ 5 cand_ok2_p3
    (FastTable.all_split _ _ 5 cand_ok2_p4
    (FastTable.all_split _ _ 5 cand_ok2_p5
    (FastTable.all_split _ _ 5 cand_ok2_p6
    (FastTable.all_split _ _ 5 cand_ok2_p7
    (FastTable.all_split _ _ 5 cand_ok2_p8
    (FastTable.all_split _ _ 5 cand_ok2_p9
    (FastTable.all_split _ _ 5 cand_ok2_p10
    (FastTable.all_split _ _ 5 cand_ok2_p11
    (FastTable.all_split _ _ 5 cand_ok2_p12
    (FastTable.all_split _ _ 5 cand_ok2_p13
    (FastTable.all_split _ _ 5 cand_ok2_p14
    (FastTable.all_split _ _ 5 cand_ok2_p15
    (FastTable.all_split _ _ 5 cand_ok2_p16
    cand_ok2_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
