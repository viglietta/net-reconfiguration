module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 13 (generated, kernel-checked)

Candidate cross pairs 1170..1259 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok13`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 13. -/
def candK13 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (145,275,0,[]), (145,276,0,[]), (145,278,0,[]),
 (145,279,0,[]), (145,280,0,[]), (145,281,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,0,2,false),(0,0,1,1,false)]),
 (145,286,0,[]), (145,562,1,[(1,1,0,1,false),(1,1,0,2,true),(1,1,1,0,true),(1,1,1,2,false)]), (145,570,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]),
 (145,571,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,572,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,573,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]),
 (145,574,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,575,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,576,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]),
 (145,577,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,578,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,579,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]),
 (145,580,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (145,581,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (145,582,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]),
 (145,701,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true),(0,1,1,2,false)]), (145,974,0,[]), (145,982,1,[(1,1,0,0,false),(1,1,0,2,true),(1,1,1,1,true)]),
 (145,983,0,[]), (145,984,0,[]), (145,985,0,[]),
 (145,986,0,[]), (145,987,0,[]), (145,988,0,[]),
 (145,989,0,[]), (145,990,0,[]), (145,991,0,[]),
 (145,992,0,[]), (145,993,0,[]), (145,994,0,[]),
 (145,996,1,[(0,1,0,2,false),(0,1,1,1,true)]), (145,997,1,[(0,1,0,2,false),(0,1,1,1,true)]), (145,1002,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (145,1003,1,[(0,1,0,2,false),(0,1,1,1,true)]), (145,1004,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]), (145,1005,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (145,1008,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]), (165,8,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (165,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (165,23,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,28,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,29,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (165,30,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (165,31,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,34,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (165,146,1,[(1,2,0,1,false),(1,2,1,1,true)]), (165,152,1,[(2,0,0,1,false),(2,0,1,0,true)]), (165,153,1,[(2,2,0,0,true),(2,2,0,2,false),(2,2,1,1,true)]),
 (165,159,1,[(1,2,0,1,false),(1,2,1,1,true)]), (165,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (165,167,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (165,172,1,[(0,0,0,2,false),(0,0,1,0,true)]), (165,173,1,[(0,0,0,2,false),(0,0,1,0,true)]), (165,174,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (165,175,1,[(0,0,0,2,false),(0,0,1,0,true)]), (165,178,1,[(0,0,0,2,false),(0,0,1,0,true)]), (165,180,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]),
 (165,181,1,[(0,2,0,0,false),(0,2,1,1,true)]), (165,185,1,[(0,2,0,0,false),(0,2,1,1,true)]), (165,222,0,[]),
 (165,223,0,[]), (165,224,0,[]), (165,232,0,[]),
 (165,233,0,[]), (165,247,0,[]), (165,248,0,[]),
 (165,249,0,[]), (165,252,0,[]), (165,253,0,[]),
 (165,254,0,[]), (165,255,0,[]), (165,256,0,[]),
 (165,257,0,[]), (165,258,0,[]), (165,259,0,[]),
 (165,260,0,[]), (165,261,0,[]), (165,262,0,[]),
 (165,263,0,[]), (165,264,0,[]), (165,278,0,[]),
 (165,279,0,[]), (165,280,0,[]), (165,562,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true),(1,0,1,1,false)])
]

private theorem cand_ok13_p0 : (candK13.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p1 : ((candK13.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p2 : (((candK13.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p3 : ((((candK13.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p4 : (((((candK13.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p5 : ((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p6 : (((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p7 : ((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p8 : (((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p9 : ((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p10 : (((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p11 : ((((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p12 : (((((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p13 : ((((((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p14 : (((((((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p15 : ((((((((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p16 : (((((((((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok13_p17 : (((((((((((((((((candK13.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 13.** -/
theorem cand_ok13 : candK13.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok13_p0
    (FastTable.all_split _ _ 5 cand_ok13_p1
    (FastTable.all_split _ _ 5 cand_ok13_p2
    (FastTable.all_split _ _ 5 cand_ok13_p3
    (FastTable.all_split _ _ 5 cand_ok13_p4
    (FastTable.all_split _ _ 5 cand_ok13_p5
    (FastTable.all_split _ _ 5 cand_ok13_p6
    (FastTable.all_split _ _ 5 cand_ok13_p7
    (FastTable.all_split _ _ 5 cand_ok13_p8
    (FastTable.all_split _ _ 5 cand_ok13_p9
    (FastTable.all_split _ _ 5 cand_ok13_p10
    (FastTable.all_split _ _ 5 cand_ok13_p11
    (FastTable.all_split _ _ 5 cand_ok13_p12
    (FastTable.all_split _ _ 5 cand_ok13_p13
    (FastTable.all_split _ _ 5 cand_ok13_p14
    (FastTable.all_split _ _ 5 cand_ok13_p15
    (FastTable.all_split _ _ 5 cand_ok13_p16
    cand_ok13_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
