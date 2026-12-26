module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 14 (generated, kernel-checked)

Candidate cross pairs 1260..1304 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok14`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 14. -/
def candK14 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (165,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,572,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (165,573,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (165,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (165,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,577,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (165,579,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,580,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (165,581,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (165,582,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (165,701,1,[(0,0,0,2,false),(0,0,1,0,true),(0,0,1,1,false)]), (165,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]),
 (165,996,1,[(0,0,0,2,false),(0,0,1,0,true)]), (165,997,1,[(0,0,0,2,false),(0,0,1,0,true)]), (165,1002,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (165,1003,1,[(0,0,0,2,false),(0,0,1,0,true)]), (165,1004,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (165,1005,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (165,1008,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (168,8,1,[(1,0,0,1,false),(1,0,1,1,false),(1,0,1,2,true)]), (168,22,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (168,23,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,28,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,29,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (168,30,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (168,31,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,34,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (168,152,1,[(2,0,0,1,false),(2,0,1,0,true)]), (168,153,0,[]), (168,159,0,[]),
 (168,166,1,[(0,0,0,1,true),(0,0,0,2,false),(0,0,1,0,true)]), (168,167,1,[(0,0,0,2,false),(0,0,1,0,true)]), (168,172,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (168,173,1,[(0,0,0,2,false),(0,0,1,0,true)]), (168,174,1,[(0,0,0,2,false),(0,0,1,0,true)]), (168,175,1,[(0,0,0,2,false),(0,0,1,0,true)]),
 (168,178,1,[(0,0,0,2,false),(0,0,1,0,true)]), (168,181,0,[]), (168,185,1,[(1,2,0,0,false),(1,2,0,1,false),(1,2,0,2,true)]),
 (168,220,1,[(2,2,0,0,true),(2,2,0,2,false),(2,2,1,1,true)]), (168,222,2,[(2,1,0,1,false),(1,2,0,1,false)]), (168,223,0,[])
]

private theorem cand_ok14_p0 : (candK14.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok14_p1 : ((candK14.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok14_p2 : (((candK14.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok14_p3 : ((((candK14.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok14_p4 : (((((candK14.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok14_p5 : ((((((candK14.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok14_p6 : (((((((candK14.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok14_p7 : ((((((((candK14.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok14_p8 : ((((((((candK14.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 14.** -/
theorem cand_ok14 : candK14.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok14_p0
    (FastTable.all_split _ _ 5 cand_ok14_p1
    (FastTable.all_split _ _ 5 cand_ok14_p2
    (FastTable.all_split _ _ 5 cand_ok14_p3
    (FastTable.all_split _ _ 5 cand_ok14_p4
    (FastTable.all_split _ _ 5 cand_ok14_p5
    (FastTable.all_split _ _ 5 cand_ok14_p6
    (FastTable.all_split _ _ 5 cand_ok14_p7
    cand_ok14_p8))))))))

end ConvexUnfolding.SectionI.CanB
