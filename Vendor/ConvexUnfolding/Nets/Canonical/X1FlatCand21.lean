module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 21 (generated, kernel-checked)

Candidate cross pairs 1305..1349 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok21`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 21. -/
def candK21 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (168,224,0,[]), (168,232,0,[]), (168,233,1,[(1,1,1,0,true),(1,1,1,1,true),(1,1,1,2,false)]),
 (168,236,1,[(0,2,0,0,false),(0,2,1,1,true)]), (168,237,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (168,238,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (168,239,1,[(0,2,0,0,false),(0,2,1,1,true)]), (168,240,1,[(0,2,0,0,false),(0,2,1,1,true)]), (168,241,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (168,242,1,[(0,2,0,0,false),(0,2,1,1,true)]), (168,247,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (168,248,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]),
 (168,249,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (168,252,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (168,253,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]),
 (168,254,1,[(0,1,0,0,false),(0,1,1,0,true),(0,1,1,2,false)]), (168,255,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (168,256,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]),
 (168,257,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (168,258,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (168,259,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]),
 (168,260,1,[(0,1,1,0,true),(0,1,1,1,true),(0,1,1,2,false)]), (168,261,0,[]), (168,262,0,[]),
 (168,263,0,[]), (168,264,0,[]), (168,278,0,[]),
 (168,279,0,[]), (168,280,0,[]), (168,562,1,[(1,0,0,0,false),(1,0,0,1,false),(1,0,0,2,true)]),
 (168,570,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,571,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,572,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (168,573,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (168,574,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,575,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (168,576,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,577,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,578,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]),
 (168,579,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,580,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]), (168,581,1,[(0,0,0,0,false),(0,0,1,1,false),(0,0,1,2,true)]),
 (168,582,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,1,false),(0,0,1,2,true)]), (168,701,1,[(0,0,0,2,false),(0,0,1,0,true)]), (168,982,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)])
]

private theorem cand_ok21_p0 : (candK21.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok21_p1 : ((candK21.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok21_p2 : (((candK21.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok21_p3 : ((((candK21.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok21_p4 : (((((candK21.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok21_p5 : ((((((candK21.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok21_p6 : (((((((candK21.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok21_p7 : ((((((((candK21.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok21_p8 : ((((((((candK21.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 21.** -/
theorem cand_ok21 : candK21.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok21_p0
    (FastTable.all_split _ _ 5 cand_ok21_p1
    (FastTable.all_split _ _ 5 cand_ok21_p2
    (FastTable.all_split _ _ 5 cand_ok21_p3
    (FastTable.all_split _ _ 5 cand_ok21_p4
    (FastTable.all_split _ _ 5 cand_ok21_p5
    (FastTable.all_split _ _ 5 cand_ok21_p6
    (FastTable.all_split _ _ 5 cand_ok21_p7
    cand_ok21_p8))))))))

end ConvexUnfolding.SectionI.CanB
