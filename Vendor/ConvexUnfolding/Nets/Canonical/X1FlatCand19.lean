module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 19 (generated, kernel-checked)

Candidate cross pairs 1710..1799 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok19`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 19. -/
def candK19 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (179,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,572,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,573,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (179,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (179,577,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (179,579,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (179,580,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (179,581,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (179,582,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (179,701,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (179,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]), (179,996,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (179,997,1,[(0,0,0,2,false),(0,0,1,0,true)]), (179,1002,1,[(0,0,0,2,false),(0,0,1,0,true)]), (179,1003,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (179,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (179,1005,1,[(0,0,0,2,false),(0,0,1,0,true)]), (179,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]),
 (182,146,1,[(1,0,0,1,false),(1,0,1,2,true)]), (182,153,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,2,true)]), (182,159,1,[(1,0,0,1,false),(1,0,1,2,true)]),
 (182,180,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (182,181,1,[(0,0,0,0,false),(0,0,1,2,true)]), (182,185,2,[(0,0,0,0,false),(1,2,0,0,false)]),
 (182,220,1,[(2,2,1,0,false),(2,2,1,1,true),(2,2,1,2,true)]), (182,222,1,[(1,2,0,1,false),(1,2,1,1,true)]), (182,236,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]),
 (182,237,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (182,238,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (182,239,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]),
 (182,240,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (182,241,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (182,242,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]),
 (183,146,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (183,153,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,1,false),(2,0,1,2,true)]), (183,159,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]),
 (183,180,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (183,181,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (183,185,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (183,222,0,[]), (184,146,1,[(1,0,0,1,false),(1,0,1,2,true)]), (184,153,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,2,true)]),
 (184,159,1,[(1,0,0,1,false),(1,0,1,2,true)]), (184,180,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (184,181,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (184,185,1,[(0,0,0,0,false),(0,0,1,2,true)]), (184,222,0,[]), (186,146,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]),
 (186,153,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,1,false),(2,0,1,2,true)]), (186,159,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (186,180,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (186,181,1,[(0,0,0,0,false),(0,0,1,2,true)]), (186,185,1,[(0,0,0,0,false),(0,0,1,2,true)]), (186,222,0,[]),
 (187,146,1,[(1,0,0,1,false),(1,0,1,2,true)]), (187,153,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,2,true)]), (187,159,1,[(1,0,0,1,false),(1,0,1,2,true)]),
 (187,180,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (187,181,1,[(0,0,0,0,false),(0,0,1,2,true)]), (187,185,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (187,222,0,[]), (188,146,1,[(1,0,0,1,false),(1,0,1,2,true)]), (188,153,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,2,true)]),
 (188,159,1,[(1,0,0,1,false),(1,0,1,2,true)]), (188,180,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (188,181,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (188,185,1,[(0,0,0,0,false),(0,0,1,2,true)]), (188,222,0,[]), (189,146,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]),
 (189,153,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,1,false),(2,0,1,2,true)]), (189,159,1,[(1,0,0,1,false),(1,0,1,2,true)]), (189,180,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (189,181,1,[(0,0,0,0,false),(0,0,1,2,true)]), (189,185,1,[(0,0,0,0,false),(0,0,1,2,true)]), (189,222,0,[]),
 (190,146,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (190,153,1,[(2,0,0,0,true),(2,0,0,2,false),(2,0,1,1,false),(2,0,1,2,true)]), (190,159,1,[(1,0,0,1,false),(1,0,1,2,true)]),
 (190,180,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (190,181,1,[(0,0,0,0,false),(0,0,1,2,true)]), (190,185,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (190,222,0,[]), (243,222,0,[]), (244,222,0,[]),
 (250,173,0,[]), (250,178,1,[(2,2,0,0,true),(2,2,0,1,false),(2,2,0,2,false)]), (250,222,1,[(2,0,0,0,true),(2,0,0,1,false),(2,0,0,2,false)])
]

private theorem cand_ok19_p0 : (candK19.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p1 : ((candK19.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p2 : (((candK19.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p3 : ((((candK19.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p4 : (((((candK19.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p5 : ((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p6 : (((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p7 : ((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p8 : (((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p9 : ((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p10 : (((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p11 : ((((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p12 : (((((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p13 : ((((((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p14 : (((((((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p15 : ((((((((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p16 : (((((((((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok19_p17 : (((((((((((((((((candK19.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 19.** -/
theorem cand_ok19 : candK19.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok19_p0
    (FastTable.all_split _ _ 5 cand_ok19_p1
    (FastTable.all_split _ _ 5 cand_ok19_p2
    (FastTable.all_split _ _ 5 cand_ok19_p3
    (FastTable.all_split _ _ 5 cand_ok19_p4
    (FastTable.all_split _ _ 5 cand_ok19_p5
    (FastTable.all_split _ _ 5 cand_ok19_p6
    (FastTable.all_split _ _ 5 cand_ok19_p7
    (FastTable.all_split _ _ 5 cand_ok19_p8
    (FastTable.all_split _ _ 5 cand_ok19_p9
    (FastTable.all_split _ _ 5 cand_ok19_p10
    (FastTable.all_split _ _ 5 cand_ok19_p11
    (FastTable.all_split _ _ 5 cand_ok19_p12
    (FastTable.all_split _ _ 5 cand_ok19_p13
    (FastTable.all_split _ _ 5 cand_ok19_p14
    (FastTable.all_split _ _ 5 cand_ok19_p15
    (FastTable.all_split _ _ 5 cand_ok19_p16
    cand_ok19_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
