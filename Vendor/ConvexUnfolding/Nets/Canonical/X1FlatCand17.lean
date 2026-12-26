module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 17 (generated, kernel-checked)

Candidate cross pairs 1530..1619 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok17`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 17. -/
def candK17 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (171,261,0,[]), (171,262,0,[]), (171,263,0,[]),
 (171,264,0,[]), (171,278,0,[]), (171,562,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true)]),
 (171,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,572,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (171,573,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (171,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (171,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,577,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (171,579,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,580,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (171,581,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (171,582,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (171,701,1,[(0,0,0,2,false),(0,0,1,0,true)]), (171,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]),
 (171,996,1,[(0,0,0,2,false),(0,0,1,0,true)]), (171,997,1,[(0,0,0,2,false),(0,0,1,0,true)]), (171,1002,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (171,1003,1,[(0,0,0,2,false),(0,0,1,0,true)]), (171,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (171,1005,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (171,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (176,8,1,[(1,0,0,1,false),(1,0,1,2,true)]), (176,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (176,23,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,28,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,29,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (176,30,1,[(0,0,0,0,false),(0,0,1,2,true)]), (176,31,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,34,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (176,152,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (176,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,167,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (176,172,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,173,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,174,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (176,175,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,178,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,222,0,[]),
 (176,223,0,[]), (176,224,0,[]), (176,232,0,[]),
 (176,233,0,[]), (176,247,0,[]), (176,248,0,[]),
 (176,249,0,[]), (176,252,0,[]), (176,253,0,[]),
 (176,254,0,[]), (176,255,0,[]), (176,256,0,[]),
 (176,257,0,[]), (176,258,0,[]), (176,259,0,[]),
 (176,260,0,[]), (176,261,0,[]), (176,262,0,[]),
 (176,263,0,[]), (176,264,0,[]), (176,278,0,[]),
 (176,279,0,[]), (176,280,0,[]), (176,562,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true)]),
 (176,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,572,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (176,573,1,[(0,0,0,0,false),(0,0,1,2,true)]), (176,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (176,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,577,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (176,579,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,580,1,[(0,0,0,0,false),(0,0,1,2,true)]), (176,581,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (176,582,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (176,701,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]),
 (176,996,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,997,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,1002,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (176,1003,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (176,1005,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)])
]

private theorem cand_ok17_p0 : (candK17.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p1 : ((candK17.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p2 : (((candK17.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p3 : ((((candK17.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p4 : (((((candK17.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p5 : ((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p6 : (((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p7 : ((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p8 : (((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p9 : ((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p10 : (((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p11 : ((((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p12 : (((((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p13 : ((((((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p14 : (((((((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p15 : ((((((((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p16 : (((((((((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok17_p17 : (((((((((((((((((candK17.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 17.** -/
theorem cand_ok17 : candK17.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok17_p0
    (FastTable.all_split _ _ 5 cand_ok17_p1
    (FastTable.all_split _ _ 5 cand_ok17_p2
    (FastTable.all_split _ _ 5 cand_ok17_p3
    (FastTable.all_split _ _ 5 cand_ok17_p4
    (FastTable.all_split _ _ 5 cand_ok17_p5
    (FastTable.all_split _ _ 5 cand_ok17_p6
    (FastTable.all_split _ _ 5 cand_ok17_p7
    (FastTable.all_split _ _ 5 cand_ok17_p8
    (FastTable.all_split _ _ 5 cand_ok17_p9
    (FastTable.all_split _ _ 5 cand_ok17_p10
    (FastTable.all_split _ _ 5 cand_ok17_p11
    (FastTable.all_split _ _ 5 cand_ok17_p12
    (FastTable.all_split _ _ 5 cand_ok17_p13
    (FastTable.all_split _ _ 5 cand_ok17_p14
    (FastTable.all_split _ _ 5 cand_ok17_p15
    (FastTable.all_split _ _ 5 cand_ok17_p16
    cand_ok17_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
