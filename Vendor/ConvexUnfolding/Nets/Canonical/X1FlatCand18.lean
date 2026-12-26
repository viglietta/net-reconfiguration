module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 18 (generated, kernel-checked)

Candidate cross pairs 1620..1709 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok18`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 18. -/
def candK18 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (176,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (177,8,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (177,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (177,23,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,28,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,29,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (177,30,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (177,31,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,34,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (177,152,1,[(2,0,0,1,false),(2,0,1,0,true)]), (177,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (177,167,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (177,172,1,[(0,0,0,2,false),(0,0,1,0,true)]), (177,173,1,[(0,0,0,2,false),(0,0,1,0,true)]), (177,174,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (177,175,1,[(0,0,0,2,false),(0,0,1,0,true)]), (177,178,1,[(0,0,0,2,false),(0,0,1,0,true)]), (177,222,0,[]),
 (177,223,0,[]), (177,224,0,[]), (177,232,0,[]),
 (177,233,0,[]), (177,247,0,[]), (177,248,0,[]),
 (177,249,0,[]), (177,252,0,[]), (177,253,0,[]),
 (177,254,0,[]), (177,255,0,[]), (177,256,0,[]),
 (177,257,0,[]), (177,258,0,[]), (177,259,0,[]),
 (177,260,0,[]), (177,261,0,[]), (177,262,0,[]),
 (177,263,0,[]), (177,264,0,[]), (177,278,0,[]),
 (177,279,0,[]), (177,280,0,[]), (177,562,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true),(1,0,1,1,false)]),
 (177,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,572,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (177,573,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (177,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (177,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,577,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (177,579,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,580,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (177,581,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (177,582,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (177,701,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (177,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]),
 (177,996,1,[(0,0,0,2,false),(0,0,1,0,true)]), (177,997,1,[(0,0,0,2,false),(0,0,1,0,true)]), (177,1002,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (177,1003,1,[(0,0,0,2,false),(0,0,1,0,true)]), (177,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (177,1005,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (177,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (179,8,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (179,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (179,23,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,28,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,29,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (179,30,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (179,31,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,34,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (179,152,1,[(2,0,0,1,false),(2,0,1,0,true)]), (179,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (179,167,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (179,172,1,[(0,0,0,2,false),(0,0,1,0,true)]), (179,173,1,[(0,0,0,2,false),(0,0,1,0,true)]), (179,174,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (179,175,1,[(0,0,0,2,false),(0,0,1,0,true)]), (179,178,2,[(0,0,0,2,false),(2,1,0,2,false)]), (179,223,0,[]),
 (179,247,0,[]), (179,248,1,[(1,1,0,0,false),(1,1,0,2,true),(1,1,1,1,true)]), (179,256,0,[]),
 (179,261,0,[]), (179,262,0,[]), (179,263,0,[]),
 (179,264,0,[]), (179,562,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true),(1,0,1,1,false)]), (179,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)])
]

private theorem cand_ok18_p0 : (candK18.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p1 : ((candK18.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p2 : (((candK18.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p3 : ((((candK18.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p4 : (((((candK18.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p5 : ((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p6 : (((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p7 : ((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p8 : (((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p9 : ((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p10 : (((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p11 : ((((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p12 : (((((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p13 : ((((((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p14 : (((((((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p15 : ((((((((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p16 : (((((((((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok18_p17 : (((((((((((((((((candK18.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 18.** -/
theorem cand_ok18 : candK18.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok18_p0
    (FastTable.all_split _ _ 5 cand_ok18_p1
    (FastTable.all_split _ _ 5 cand_ok18_p2
    (FastTable.all_split _ _ 5 cand_ok18_p3
    (FastTable.all_split _ _ 5 cand_ok18_p4
    (FastTable.all_split _ _ 5 cand_ok18_p5
    (FastTable.all_split _ _ 5 cand_ok18_p6
    (FastTable.all_split _ _ 5 cand_ok18_p7
    (FastTable.all_split _ _ 5 cand_ok18_p8
    (FastTable.all_split _ _ 5 cand_ok18_p9
    (FastTable.all_split _ _ 5 cand_ok18_p10
    (FastTable.all_split _ _ 5 cand_ok18_p11
    (FastTable.all_split _ _ 5 cand_ok18_p12
    (FastTable.all_split _ _ 5 cand_ok18_p13
    (FastTable.all_split _ _ 5 cand_ok18_p14
    (FastTable.all_split _ _ 5 cand_ok18_p15
    (FastTable.all_split _ _ 5 cand_ok18_p16
    cand_ok18_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
