module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 15 (generated, kernel-checked)

Candidate cross pairs 1350..1439 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok15`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 15. -/
def candK15 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (168,983,0,[]), (168,989,0,[]), (168,996,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (168,997,1,[(0,0,0,2,false),(0,0,1,0,true)]), (168,1002,1,[(0,0,0,2,false),(0,0,1,0,true)]), (168,1003,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (168,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (168,1005,1,[(0,0,0,2,false),(0,0,1,0,true)]), (168,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (169,8,1,[(1,0,0,1,false),(1,0,1,2,true)]), (169,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,23,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (169,28,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,29,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,30,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (169,31,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,34,1,[(0,0,0,0,false),(0,0,1,2,true)]), (169,152,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]),
 (169,153,0,[]), (169,159,0,[]), (169,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (169,167,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,172,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,173,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (169,174,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,175,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,178,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (169,181,0,[]), (169,185,1,[(1,1,0,0,false),(1,1,0,1,false),(1,1,0,2,true)]), (169,220,1,[(2,1,0,0,true),(2,1,0,2,false),(2,1,1,0,true),(2,1,1,2,false)]),
 (169,222,1,[(1,1,0,1,false),(1,1,1,0,true),(1,1,1,2,false)]), (169,223,0,[]), (169,224,0,[]),
 (169,232,0,[]), (169,233,0,[]), (169,236,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]),
 (169,237,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (169,238,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (169,239,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]),
 (169,240,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (169,241,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (169,242,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]),
 (169,247,0,[]), (169,248,0,[]), (169,249,0,[]),
 (169,252,0,[]), (169,253,0,[]), (169,254,0,[]),
 (169,255,0,[]), (169,256,0,[]), (169,257,0,[]),
 (169,258,0,[]), (169,259,0,[]), (169,260,0,[]),
 (169,261,0,[]), (169,262,0,[]), (169,263,0,[]),
 (169,264,0,[]), (169,278,0,[]), (169,279,0,[]),
 (169,280,0,[]), (169,562,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true)]), (169,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (169,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,572,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,573,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (169,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (169,577,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (169,579,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (169,580,1,[(0,0,0,0,false),(0,0,1,2,true)]), (169,581,1,[(0,0,0,0,false),(0,0,1,2,true)]), (169,582,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (169,701,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]), (169,983,0,[]),
 (169,989,0,[]), (169,996,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,997,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (169,1002,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,1003,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (169,1005,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (169,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (170,8,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]),
 (170,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,23,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,28,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)])
]

private theorem cand_ok15_p0 : (candK15.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p1 : ((candK15.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p2 : (((candK15.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p3 : ((((candK15.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p4 : (((((candK15.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p5 : ((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p6 : (((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p7 : ((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p8 : (((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p9 : ((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p10 : (((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p11 : ((((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p12 : (((((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p13 : ((((((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p14 : (((((((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p15 : ((((((((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p16 : (((((((((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok15_p17 : (((((((((((((((((candK15.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 15.** -/
theorem cand_ok15 : candK15.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok15_p0
    (FastTable.all_split _ _ 5 cand_ok15_p1
    (FastTable.all_split _ _ 5 cand_ok15_p2
    (FastTable.all_split _ _ 5 cand_ok15_p3
    (FastTable.all_split _ _ 5 cand_ok15_p4
    (FastTable.all_split _ _ 5 cand_ok15_p5
    (FastTable.all_split _ _ 5 cand_ok15_p6
    (FastTable.all_split _ _ 5 cand_ok15_p7
    (FastTable.all_split _ _ 5 cand_ok15_p8
    (FastTable.all_split _ _ 5 cand_ok15_p9
    (FastTable.all_split _ _ 5 cand_ok15_p10
    (FastTable.all_split _ _ 5 cand_ok15_p11
    (FastTable.all_split _ _ 5 cand_ok15_p12
    (FastTable.all_split _ _ 5 cand_ok15_p13
    (FastTable.all_split _ _ 5 cand_ok15_p14
    (FastTable.all_split _ _ 5 cand_ok15_p15
    (FastTable.all_split _ _ 5 cand_ok15_p16
    cand_ok15_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
