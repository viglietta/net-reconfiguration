module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 4 (generated, kernel-checked)

Candidate cross pairs 360..449 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok4`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 4. -/
def candK4 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (25,996,1,[(0,0,0,2,false),(0,0,1,0,true)]), (25,997,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (25,1002,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (25,1003,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (25,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (25,1005,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (25,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (26,8,1,[(1,0,0,1,false),(1,0,1,2,true)]), (26,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (26,23,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,28,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,29,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (26,30,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,31,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,34,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (26,78,0,[]), (26,79,0,[]), (26,80,0,[]),
 (26,88,0,[]), (26,89,0,[]), (26,103,0,[]),
 (26,104,0,[]), (26,105,0,[]), (26,108,0,[]),
 (26,109,0,[]), (26,110,0,[]), (26,111,0,[]),
 (26,112,0,[]), (26,113,0,[]), (26,114,0,[]),
 (26,115,0,[]), (26,116,0,[]), (26,117,0,[]),
 (26,118,0,[]), (26,119,0,[]), (26,120,0,[]),
 (26,134,0,[]), (26,135,0,[]), (26,136,0,[]),
 (26,152,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (26,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,167,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (26,172,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,173,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,174,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (26,175,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,178,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,562,1,[(1,0,0,1,false),(1,0,1,2,true)]),
 (26,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (26,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (26,572,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (26,573,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (26,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (26,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (26,577,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (26,579,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,580,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,581,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (26,582,1,[(0,0,0,0,false),(0,0,1,2,true)]), (26,701,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (26,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]),
 (26,996,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,997,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,1002,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (26,1003,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (26,1005,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (26,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (27,8,1,[(1,0,0,1,false),(1,0,1,2,true)]), (27,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (27,23,1,[(0,0,0,0,false),(0,0,1,2,true)]), (27,28,1,[(0,0,0,0,false),(0,0,1,2,true)]), (27,29,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (27,30,1,[(0,0,0,0,false),(0,0,1,2,true)]), (27,31,1,[(0,0,0,0,false),(0,0,1,2,true)]), (27,34,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (27,78,1,[(1,1,0,0,false),(1,1,0,1,false),(1,1,0,2,true)]), (27,79,0,[]), (27,89,1,[(2,1,0,1,false),(2,1,1,1,true)]),
 (27,103,1,[(0,1,0,2,false),(0,1,1,1,true)]), (27,104,1,[(0,1,0,2,false),(0,1,1,1,true)]), (27,105,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]),
 (27,108,1,[(0,1,0,2,false),(0,1,1,1,true)]), (27,109,1,[(0,1,0,2,false),(0,1,1,1,true)]), (27,110,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (27,111,1,[(0,1,0,2,false),(0,1,1,1,true)]), (27,112,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]), (27,113,1,[(0,1,0,2,false),(0,1,1,1,true)])
]

private theorem cand_ok4_p0 : (candK4.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p1 : ((candK4.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p2 : (((candK4.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p3 : ((((candK4.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p4 : (((((candK4.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p5 : ((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p6 : (((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p7 : ((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p8 : (((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p9 : ((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p10 : (((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p11 : ((((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p12 : (((((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p13 : ((((((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p14 : (((((((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p15 : ((((((((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p16 : (((((((((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok4_p17 : (((((((((((((((((candK4.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 4.** -/
theorem cand_ok4 : candK4.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok4_p0
    (FastTable.all_split _ _ 5 cand_ok4_p1
    (FastTable.all_split _ _ 5 cand_ok4_p2
    (FastTable.all_split _ _ 5 cand_ok4_p3
    (FastTable.all_split _ _ 5 cand_ok4_p4
    (FastTable.all_split _ _ 5 cand_ok4_p5
    (FastTable.all_split _ _ 5 cand_ok4_p6
    (FastTable.all_split _ _ 5 cand_ok4_p7
    (FastTable.all_split _ _ 5 cand_ok4_p8
    (FastTable.all_split _ _ 5 cand_ok4_p9
    (FastTable.all_split _ _ 5 cand_ok4_p10
    (FastTable.all_split _ _ 5 cand_ok4_p11
    (FastTable.all_split _ _ 5 cand_ok4_p12
    (FastTable.all_split _ _ 5 cand_ok4_p13
    (FastTable.all_split _ _ 5 cand_ok4_p14
    (FastTable.all_split _ _ 5 cand_ok4_p15
    (FastTable.all_split _ _ 5 cand_ok4_p16
    cand_ok4_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
