module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 6 (generated, kernel-checked)

Candidate cross pairs 540..629 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok6`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 6. -/
def candK6 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (32,580,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (32,581,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (32,582,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (32,701,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (32,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]), (32,996,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (32,997,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (32,1002,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (32,1003,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (32,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (32,1005,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (32,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (33,8,1,[(1,0,0,1,false),(1,0,1,2,true)]), (33,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (33,23,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (33,28,1,[(0,0,0,0,false),(0,0,1,2,true)]), (33,29,1,[(0,0,0,0,false),(0,0,1,2,true)]), (33,30,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (33,31,1,[(0,0,0,0,false),(0,0,1,2,true)]), (33,34,1,[(0,0,0,0,false),(0,0,1,2,true)]), (33,78,0,[]),
 (33,79,0,[]), (33,80,0,[]), (33,88,0,[]),
 (33,89,0,[]), (33,103,0,[]), (33,104,0,[]),
 (33,105,0,[]), (33,108,0,[]), (33,109,0,[]),
 (33,110,0,[]), (33,111,0,[]), (33,112,0,[]),
 (33,113,0,[]), (33,114,0,[]), (33,115,0,[]),
 (33,116,0,[]), (33,117,0,[]), (33,118,0,[]),
 (33,119,0,[]), (33,120,0,[]), (33,134,0,[]),
 (33,135,0,[]), (33,136,0,[]), (33,152,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]),
 (33,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,167,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,172,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (33,173,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,174,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,175,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (33,178,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,562,1,[(1,0,0,1,false),(1,0,1,2,true)]), (33,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (33,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (33,572,1,[(0,0,0,0,false),(0,0,1,2,true)]), (33,573,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (33,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (33,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (33,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (33,577,1,[(0,0,0,0,false),(0,0,1,2,true)]), (33,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (33,579,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (33,580,1,[(0,0,0,0,false),(0,0,1,2,true)]), (33,581,1,[(0,0,0,0,false),(0,0,1,2,true)]), (33,582,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (33,701,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (33,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]), (33,996,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (33,997,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,1002,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,1003,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (33,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,1005,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (33,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (35,8,1,[(1,0,0,1,false),(1,0,1,2,true)]), (35,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (35,23,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (35,28,1,[(0,0,0,0,false),(0,0,1,2,true)]), (35,29,1,[(0,0,0,0,false),(0,0,1,2,true)]), (35,30,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (35,31,1,[(0,0,0,0,false),(0,0,1,2,true)]), (35,34,2,[(1,2,0,0,false),(0,0,0,0,false)]), (35,79,0,[]),
 (35,103,0,[]), (35,104,1,[(2,2,0,0,true),(2,2,0,2,false),(2,2,1,1,true)]), (35,112,0,[]),
 (35,117,0,[]), (35,118,0,[]), (35,119,0,[])
]

private theorem cand_ok6_p0 : (candK6.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p1 : ((candK6.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p2 : (((candK6.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p3 : ((((candK6.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p4 : (((((candK6.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p5 : ((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p6 : (((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p7 : ((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p8 : (((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p9 : ((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p10 : (((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p11 : ((((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p12 : (((((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p13 : ((((((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p14 : (((((((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p15 : ((((((((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p16 : (((((((((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok6_p17 : (((((((((((((((((candK6.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 6.** -/
theorem cand_ok6 : candK6.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok6_p0
    (FastTable.all_split _ _ 5 cand_ok6_p1
    (FastTable.all_split _ _ 5 cand_ok6_p2
    (FastTable.all_split _ _ 5 cand_ok6_p3
    (FastTable.all_split _ _ 5 cand_ok6_p4
    (FastTable.all_split _ _ 5 cand_ok6_p5
    (FastTable.all_split _ _ 5 cand_ok6_p6
    (FastTable.all_split _ _ 5 cand_ok6_p7
    (FastTable.all_split _ _ 5 cand_ok6_p8
    (FastTable.all_split _ _ 5 cand_ok6_p9
    (FastTable.all_split _ _ 5 cand_ok6_p10
    (FastTable.all_split _ _ 5 cand_ok6_p11
    (FastTable.all_split _ _ 5 cand_ok6_p12
    (FastTable.all_split _ _ 5 cand_ok6_p13
    (FastTable.all_split _ _ 5 cand_ok6_p14
    (FastTable.all_split _ _ 5 cand_ok6_p15
    (FastTable.all_split _ _ 5 cand_ok6_p16
    cand_ok6_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
