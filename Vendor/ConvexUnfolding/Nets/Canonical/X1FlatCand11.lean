module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 11 (generated, kernel-checked)

Candidate cross pairs 990..1079 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok11`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 11. -/
def candK11 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (140,254,0,[]), (140,255,0,[]), (140,256,0,[]),
 (140,257,0,[]), (140,258,0,[]), (140,259,0,[]),
 (140,260,0,[]), (140,261,0,[]), (140,262,0,[]),
 (140,263,0,[]), (140,264,0,[]), (140,265,0,[]),
 (140,266,0,[]), (140,267,0,[]), (140,268,0,[]),
 (140,269,0,[]), (140,270,0,[]), (140,271,0,[]),
 (140,272,0,[]), (140,275,0,[]), (140,276,0,[]),
 (140,278,0,[]), (140,279,0,[]), (140,280,0,[]),
 (140,281,1,[(0,2,0,1,true),(0,2,0,2,false),(0,2,1,0,false),(0,2,1,2,true)]), (140,286,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,1,false),(2,0,1,2,true)]), (140,562,1,[(1,1,0,1,false),(1,1,1,0,true),(1,1,1,2,false)]),
 (140,570,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true)]), (140,571,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (140,572,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]),
 (140,573,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (140,574,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (140,575,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]),
 (140,576,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (140,577,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (140,578,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]),
 (140,579,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (140,580,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (140,581,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]),
 (140,582,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (140,701,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (140,974,0,[]),
 (140,982,1,[(1,1,0,0,false),(1,1,0,2,true),(1,1,1,1,true)]), (140,983,0,[]), (140,984,0,[]),
 (140,985,0,[]), (140,986,0,[]), (140,987,0,[]),
 (140,988,0,[]), (140,989,0,[]), (140,990,0,[]),
 (140,991,0,[]), (140,992,0,[]), (140,993,0,[]),
 (140,994,0,[]), (140,996,1,[(0,1,0,2,false),(0,1,1,1,true),(0,1,1,2,false)]), (140,997,1,[(0,1,0,2,false),(0,1,1,1,true),(0,1,1,2,false)]),
 (140,1002,1,[(0,1,0,2,false),(0,1,1,1,true),(0,1,1,2,false)]), (140,1003,1,[(0,1,0,2,false),(0,1,1,1,true),(0,1,1,2,false)]), (140,1004,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true),(0,1,1,2,false)]),
 (140,1005,1,[(0,1,0,2,false),(0,1,1,1,true),(0,1,1,2,false)]), (140,1008,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true),(0,1,1,2,false)]), (145,8,1,[(1,1,0,1,false),(1,1,1,0,true),(1,1,1,2,false)]),
 (145,22,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,23,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,28,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]),
 (145,29,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]), (145,30,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (145,31,1,[(0,1,0,0,false),(0,1,0,1,true),(0,1,1,0,true),(0,1,1,2,false)]),
 (145,34,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (145,141,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (145,143,1,[(1,0,0,1,false),(1,0,0,2,true),(1,0,1,2,true)]),
 (145,144,1,[(0,0,0,0,false),(0,0,1,2,true)]), (145,146,2,[(1,2,0,0,false),(0,0,0,0,false)]), (145,147,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (145,148,1,[(0,0,0,0,false),(0,0,1,2,true)]), (145,149,1,[(0,0,0,0,false),(0,0,1,2,true)]), (145,150,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (145,151,1,[(0,0,0,0,false),(0,0,1,2,true)]), (145,152,1,[(2,1,0,1,false),(2,1,1,1,true)]), (145,153,1,[(2,2,1,0,false),(2,2,1,1,true),(2,2,1,2,true)]),
 (145,154,0,[]), (145,155,0,[]), (145,156,0,[]),
 (145,157,0,[]), (145,158,0,[]), (145,159,1,[(1,2,1,0,false),(1,2,1,1,true),(1,2,1,2,true)]),
 (145,160,0,[]), (145,161,0,[]), (145,162,0,[])
]

private theorem cand_ok11_p0 : (candK11.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p1 : ((candK11.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p2 : (((candK11.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p3 : ((((candK11.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p4 : (((((candK11.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p5 : ((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p6 : (((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p7 : ((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p8 : (((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p9 : ((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p10 : (((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p11 : ((((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p12 : (((((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p13 : ((((((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p14 : (((((((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p15 : ((((((((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p16 : (((((((((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok11_p17 : (((((((((((((((((candK11.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 11.** -/
theorem cand_ok11 : candK11.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok11_p0
    (FastTable.all_split _ _ 5 cand_ok11_p1
    (FastTable.all_split _ _ 5 cand_ok11_p2
    (FastTable.all_split _ _ 5 cand_ok11_p3
    (FastTable.all_split _ _ 5 cand_ok11_p4
    (FastTable.all_split _ _ 5 cand_ok11_p5
    (FastTable.all_split _ _ 5 cand_ok11_p6
    (FastTable.all_split _ _ 5 cand_ok11_p7
    (FastTable.all_split _ _ 5 cand_ok11_p8
    (FastTable.all_split _ _ 5 cand_ok11_p9
    (FastTable.all_split _ _ 5 cand_ok11_p10
    (FastTable.all_split _ _ 5 cand_ok11_p11
    (FastTable.all_split _ _ 5 cand_ok11_p12
    (FastTable.all_split _ _ 5 cand_ok11_p13
    (FastTable.all_split _ _ 5 cand_ok11_p14
    (FastTable.all_split _ _ 5 cand_ok11_p15
    (FastTable.all_split _ _ 5 cand_ok11_p16
    cand_ok11_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
