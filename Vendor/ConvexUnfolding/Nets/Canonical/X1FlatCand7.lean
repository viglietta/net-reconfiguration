module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 7 (generated, kernel-checked)

Candidate cross pairs 630..719 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok7`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 7. -/
def candK7 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (35,120,0,[]), (35,152,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (35,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (35,167,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (35,172,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (35,173,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (35,174,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (35,175,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (35,178,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (35,562,1,[(1,0,0,1,false),(1,0,1,2,true)]), (35,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (35,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (35,572,1,[(0,0,0,0,false),(0,0,1,2,true)]), (35,573,1,[(0,0,0,0,false),(0,0,1,2,true)]), (35,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (35,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (35,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (35,577,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (35,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (35,579,1,[(0,0,0,0,false),(0,0,1,2,true)]), (35,580,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (35,581,1,[(0,0,0,0,false),(0,0,1,2,true)]), (35,582,1,[(0,0,0,0,false),(0,0,1,2,true)]), (35,701,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (35,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]), (35,996,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (35,997,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (35,1002,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (35,1003,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (35,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (35,1005,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (35,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (38,2,1,[(2,0,0,1,false),(2,0,1,0,true)]),
 (38,9,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]), (38,15,1,[(2,0,0,1,false),(2,0,1,0,true)]), (38,36,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (38,37,1,[(0,0,0,2,false),(0,0,1,0,true)]), (38,41,2,[(2,1,0,2,false),(0,0,0,2,false)]), (38,76,1,[(1,1,1,0,true),(1,1,1,1,true),(1,1,1,2,false)]),
 (38,78,1,[(2,1,0,1,false),(2,1,1,1,true)]), (38,92,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (38,93,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]),
 (38,94,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (38,95,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (38,96,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]),
 (38,97,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (38,98,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (39,2,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]),
 (39,9,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]), (39,15,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (39,36,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]),
 (39,37,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (39,41,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (39,78,0,[]),
 (40,2,1,[(2,0,0,1,false),(2,0,1,0,true)]), (40,9,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]), (40,15,1,[(2,0,0,1,false),(2,0,1,0,true)]),
 (40,36,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (40,37,1,[(0,0,0,2,false),(0,0,1,0,true)]), (40,41,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (40,78,0,[]), (42,2,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (42,9,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]),
 (42,15,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (42,36,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (42,37,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (42,41,1,[(0,0,0,2,false),(0,0,1,0,true)]), (42,78,0,[]), (43,2,1,[(2,0,0,1,false),(2,0,1,0,true)]),
 (43,9,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]), (43,15,1,[(2,0,0,1,false),(2,0,1,0,true)]), (43,36,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (43,37,1,[(0,0,0,2,false),(0,0,1,0,true)]), (43,41,1,[(0,0,0,2,false),(0,0,1,0,true)]), (43,78,0,[]),
 (44,2,1,[(2,0,0,1,false),(2,0,1,0,true)]), (44,9,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]), (44,15,1,[(2,0,0,1,false),(2,0,1,0,true)]),
 (44,36,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (44,37,1,[(0,0,0,2,false),(0,0,1,0,true)]), (44,41,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (44,78,0,[]), (45,2,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)]), (45,9,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)]),
 (45,15,1,[(2,0,0,1,false),(2,0,1,0,true)]), (45,36,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (45,37,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (45,41,1,[(0,0,0,2,false),(0,0,1,0,true)]), (45,78,0,[]), (46,2,1,[(2,0,0,1,false),(2,0,1,0,true),(2,0,1,1,false)])
]

private theorem cand_ok7_p0 : (candK7.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p1 : ((candK7.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p2 : (((candK7.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p3 : ((((candK7.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p4 : (((((candK7.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p5 : ((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p6 : (((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p7 : ((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p8 : (((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p9 : ((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p10 : (((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p11 : ((((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p12 : (((((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p13 : ((((((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p14 : (((((((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p15 : ((((((((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p16 : (((((((((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok7_p17 : (((((((((((((((((candK7.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 7.** -/
theorem cand_ok7 : candK7.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok7_p0
    (FastTable.all_split _ _ 5 cand_ok7_p1
    (FastTable.all_split _ _ 5 cand_ok7_p2
    (FastTable.all_split _ _ 5 cand_ok7_p3
    (FastTable.all_split _ _ 5 cand_ok7_p4
    (FastTable.all_split _ _ 5 cand_ok7_p5
    (FastTable.all_split _ _ 5 cand_ok7_p6
    (FastTable.all_split _ _ 5 cand_ok7_p7
    (FastTable.all_split _ _ 5 cand_ok7_p8
    (FastTable.all_split _ _ 5 cand_ok7_p9
    (FastTable.all_split _ _ 5 cand_ok7_p10
    (FastTable.all_split _ _ 5 cand_ok7_p11
    (FastTable.all_split _ _ 5 cand_ok7_p12
    (FastTable.all_split _ _ 5 cand_ok7_p13
    (FastTable.all_split _ _ 5 cand_ok7_p14
    (FastTable.all_split _ _ 5 cand_ok7_p15
    (FastTable.all_split _ _ 5 cand_ok7_p16
    cand_ok7_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
