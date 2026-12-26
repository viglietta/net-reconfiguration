module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 5 (generated, kernel-checked)

Candidate cross pairs 450..539 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok5`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 5. -/
def candK5 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (27,114,1,[(0,1,0,2,false),(0,1,1,1,true)]), (27,115,1,[(0,1,0,2,false),(0,1,1,1,true)]), (27,116,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (27,117,0,[]), (27,118,0,[]), (27,119,0,[]),
 (27,120,0,[]), (27,134,0,[]), (27,152,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]),
 (27,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,167,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,172,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (27,173,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,174,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,175,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (27,178,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,562,1,[(1,0,0,1,false),(1,0,1,2,true)]), (27,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (27,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (27,572,1,[(0,0,0,0,false),(0,0,1,2,true)]), (27,573,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (27,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (27,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (27,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (27,577,1,[(0,0,0,0,false),(0,0,1,2,true)]), (27,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (27,579,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (27,580,1,[(0,0,0,0,false),(0,0,1,2,true)]), (27,581,1,[(0,0,0,0,false),(0,0,1,2,true)]), (27,582,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (27,701,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (27,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]), (27,996,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (27,997,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,1002,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,1003,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (27,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,1005,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (32,8,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (32,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (32,23,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (32,28,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (32,29,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (32,30,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (32,31,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (32,34,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (32,78,0,[]),
 (32,79,0,[]), (32,80,0,[]), (32,88,0,[]),
 (32,89,0,[]), (32,103,0,[]), (32,104,0,[]),
 (32,105,0,[]), (32,108,0,[]), (32,109,0,[]),
 (32,110,0,[]), (32,111,0,[]), (32,112,0,[]),
 (32,113,0,[]), (32,114,0,[]), (32,115,0,[]),
 (32,116,0,[]), (32,117,0,[]), (32,118,0,[]),
 (32,119,0,[]), (32,120,0,[]), (32,134,0,[]),
 (32,135,0,[]), (32,136,0,[]), (32,152,1,[(2,0,0,1,false),(2,0,1,0,true)]),
 (32,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (32,167,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (32,172,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (32,173,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (32,174,1,[(0,0,0,2,false),(0,0,1,0,true)]), (32,175,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (32,178,1,[(0,0,0,2,false),(0,0,1,0,true)]), (32,562,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (32,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (32,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (32,572,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (32,573,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (32,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (32,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (32,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (32,577,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (32,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (32,579,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)])
]

private theorem cand_ok5_p0 : (candK5.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p1 : ((candK5.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p2 : (((candK5.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p3 : ((((candK5.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p4 : (((((candK5.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p5 : ((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p6 : (((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p7 : ((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p8 : (((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p9 : ((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p10 : (((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p11 : ((((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p12 : (((((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p13 : ((((((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p14 : (((((((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p15 : ((((((((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p16 : (((((((((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok5_p17 : (((((((((((((((((candK5.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 5.** -/
theorem cand_ok5 : candK5.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok5_p0
    (FastTable.all_split _ _ 5 cand_ok5_p1
    (FastTable.all_split _ _ 5 cand_ok5_p2
    (FastTable.all_split _ _ 5 cand_ok5_p3
    (FastTable.all_split _ _ 5 cand_ok5_p4
    (FastTable.all_split _ _ 5 cand_ok5_p5
    (FastTable.all_split _ _ 5 cand_ok5_p6
    (FastTable.all_split _ _ 5 cand_ok5_p7
    (FastTable.all_split _ _ 5 cand_ok5_p8
    (FastTable.all_split _ _ 5 cand_ok5_p9
    (FastTable.all_split _ _ 5 cand_ok5_p10
    (FastTable.all_split _ _ 5 cand_ok5_p11
    (FastTable.all_split _ _ 5 cand_ok5_p12
    (FastTable.all_split _ _ 5 cand_ok5_p13
    (FastTable.all_split _ _ 5 cand_ok5_p14
    (FastTable.all_split _ _ 5 cand_ok5_p15
    (FastTable.all_split _ _ 5 cand_ok5_p16
    cand_ok5_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
