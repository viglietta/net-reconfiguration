module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 16 (generated, kernel-checked)

Candidate cross pairs 1440..1529 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok16`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 16. -/
def candK16 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (170,29,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,30,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (170,31,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (170,34,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (170,152,1,[(2,0,0,1,false),(2,0,1,0,true)]), (170,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (170,167,1,[(0,0,0,2,false),(0,0,1,0,true)]), (170,172,1,[(0,0,0,2,false),(0,0,1,0,true)]), (170,173,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (170,174,1,[(0,0,0,2,false),(0,0,1,0,true)]), (170,175,1,[(0,0,0,2,false),(0,0,1,0,true)]), (170,178,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (170,222,0,[]), (170,223,0,[]), (170,224,0,[]),
 (170,232,0,[]), (170,233,0,[]), (170,247,0,[]),
 (170,248,0,[]), (170,249,0,[]), (170,252,0,[]),
 (170,253,0,[]), (170,254,0,[]), (170,255,0,[]),
 (170,256,0,[]), (170,257,0,[]), (170,258,0,[]),
 (170,259,0,[]), (170,260,0,[]), (170,261,0,[]),
 (170,262,0,[]), (170,263,0,[]), (170,264,0,[]),
 (170,278,0,[]), (170,279,0,[]), (170,280,0,[]),
 (170,562,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true),(1,0,1,1,false)]), (170,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (170,572,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,573,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (170,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (170,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,577,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (170,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,579,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,580,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (170,581,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (170,582,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (170,701,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (170,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]), (170,996,1,[(0,0,0,2,false),(0,0,1,0,true)]), (170,997,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (170,1002,1,[(0,0,0,2,false),(0,0,1,0,true)]), (170,1003,1,[(0,0,0,2,false),(0,0,1,0,true)]), (170,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (170,1005,1,[(0,0,0,2,false),(0,0,1,0,true)]), (170,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (171,8,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]),
 (171,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,23,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,28,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (171,29,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,30,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (171,31,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (171,34,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (171,152,1,[(2,0,0,1,false),(2,0,1,0,true)]), (171,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (171,167,1,[(0,0,0,2,false),(0,0,1,0,true)]), (171,172,1,[(0,0,0,2,false),(0,0,1,0,true)]), (171,173,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (171,174,1,[(0,0,0,2,false),(0,0,1,0,true)]), (171,175,1,[(0,0,0,2,false),(0,0,1,0,true)]), (171,178,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (171,222,1,[(2,2,0,0,true),(2,2,0,1,false),(2,2,0,2,false)]), (171,223,0,[]), (171,233,1,[(1,2,0,1,false),(1,2,1,1,true)]),
 (171,247,1,[(0,2,0,0,false),(0,2,1,1,true)]), (171,248,1,[(0,2,0,0,false),(0,2,1,1,true)]), (171,249,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]),
 (171,252,1,[(0,2,0,0,false),(0,2,1,1,true)]), (171,253,1,[(0,2,0,0,false),(0,2,1,1,true)]), (171,254,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (171,255,1,[(0,2,0,0,false),(0,2,1,1,true)]), (171,256,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (171,257,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (171,258,1,[(0,2,0,0,false),(0,2,1,1,true)]), (171,259,1,[(0,2,0,0,false),(0,2,1,1,true)]), (171,260,1,[(0,2,0,0,false),(0,2,1,1,true)])
]

private theorem cand_ok16_p0 : (candK16.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p1 : ((candK16.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p2 : (((candK16.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p3 : ((((candK16.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p4 : (((((candK16.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p5 : ((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p6 : (((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p7 : ((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p8 : (((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p9 : ((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p10 : (((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p11 : ((((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p12 : (((((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p13 : ((((((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p14 : (((((((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p15 : ((((((((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p16 : (((((((((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok16_p17 : (((((((((((((((((candK16.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 16.** -/
theorem cand_ok16 : candK16.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok16_p0
    (FastTable.all_split _ _ 5 cand_ok16_p1
    (FastTable.all_split _ _ 5 cand_ok16_p2
    (FastTable.all_split _ _ 5 cand_ok16_p3
    (FastTable.all_split _ _ 5 cand_ok16_p4
    (FastTable.all_split _ _ 5 cand_ok16_p5
    (FastTable.all_split _ _ 5 cand_ok16_p6
    (FastTable.all_split _ _ 5 cand_ok16_p7
    (FastTable.all_split _ _ 5 cand_ok16_p8
    (FastTable.all_split _ _ 5 cand_ok16_p9
    (FastTable.all_split _ _ 5 cand_ok16_p10
    (FastTable.all_split _ _ 5 cand_ok16_p11
    (FastTable.all_split _ _ 5 cand_ok16_p12
    (FastTable.all_split _ _ 5 cand_ok16_p13
    (FastTable.all_split _ _ 5 cand_ok16_p14
    (FastTable.all_split _ _ 5 cand_ok16_p15
    (FastTable.all_split _ _ 5 cand_ok16_p16
    cand_ok16_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
