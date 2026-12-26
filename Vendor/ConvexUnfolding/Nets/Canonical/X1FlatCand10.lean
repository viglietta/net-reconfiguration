module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 10 (generated, kernel-checked)

Candidate cross pairs 900..989 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok10`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 10. -/
def candK10 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (140,143,1,[(1,2,0,1,false),(1,2,0,2,true),(1,2,1,0,false),(1,2,1,1,true)]), (140,144,1,[(0,2,0,0,false),(0,2,1,1,true)]), (140,146,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (140,147,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (140,148,1,[(0,2,0,0,false),(0,2,1,1,true)]), (140,149,1,[(0,2,0,0,false),(0,2,1,1,true)]),
 (140,150,1,[(0,2,0,0,false),(0,2,1,1,true)]), (140,151,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,1,true)]), (140,152,1,[(2,1,0,1,false),(2,1,1,1,true)]),
 (140,153,0,[]), (140,154,0,[]), (140,155,0,[]),
 (140,156,0,[]), (140,157,0,[]), (140,158,0,[]),
 (140,159,0,[]), (140,160,0,[]), (140,161,0,[]),
 (140,162,0,[]), (140,163,0,[]), (140,164,0,[]),
 (140,166,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]), (140,167,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]), (140,172,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (140,173,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]), (140,174,1,[(0,1,0,2,false),(0,1,1,1,true)]), (140,175,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (140,178,1,[(0,1,0,2,false),(0,1,1,1,true)]), (140,180,0,[]), (140,181,0,[]),
 (140,185,0,[]), (140,191,0,[]), (140,192,0,[]),
 (140,193,0,[]), (140,194,0,[]), (140,195,0,[]),
 (140,196,0,[]), (140,197,0,[]), (140,198,0,[]),
 (140,199,0,[]), (140,200,0,[]), (140,201,0,[]),
 (140,202,0,[]), (140,203,0,[]), (140,204,0,[]),
 (140,205,0,[]), (140,206,0,[]), (140,207,0,[]),
 (140,208,0,[]), (140,209,0,[]), (140,210,0,[]),
 (140,211,0,[]), (140,212,0,[]), (140,213,0,[]),
 (140,214,0,[]), (140,215,0,[]), (140,216,0,[]),
 (140,217,0,[]), (140,218,0,[]), (140,219,0,[]),
 (140,220,0,[]), (140,221,0,[]), (140,222,0,[]),
 (140,223,0,[]), (140,224,0,[]), (140,225,0,[]),
 (140,226,0,[]), (140,227,0,[]), (140,228,0,[]),
 (140,229,0,[]), (140,230,0,[]), (140,231,0,[]),
 (140,232,0,[]), (140,233,0,[]), (140,234,0,[]),
 (140,235,0,[]), (140,236,0,[]), (140,237,0,[]),
 (140,238,0,[]), (140,239,0,[]), (140,240,0,[]),
 (140,241,0,[]), (140,242,0,[]), (140,245,0,[]),
 (140,246,0,[]), (140,247,0,[]), (140,248,0,[]),
 (140,249,0,[]), (140,252,0,[]), (140,253,0,[])
]

private theorem cand_ok10_p0 : (candK10.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p1 : ((candK10.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p2 : (((candK10.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p3 : ((((candK10.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p4 : (((((candK10.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p5 : ((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p6 : (((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p7 : ((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p8 : (((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p9 : ((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p10 : (((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p11 : ((((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p12 : (((((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p13 : ((((((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p14 : (((((((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p15 : ((((((((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p16 : (((((((((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok10_p17 : (((((((((((((((((candK10.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 10.** -/
theorem cand_ok10 : candK10.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok10_p0
    (FastTable.all_split _ _ 5 cand_ok10_p1
    (FastTable.all_split _ _ 5 cand_ok10_p2
    (FastTable.all_split _ _ 5 cand_ok10_p3
    (FastTable.all_split _ _ 5 cand_ok10_p4
    (FastTable.all_split _ _ 5 cand_ok10_p5
    (FastTable.all_split _ _ 5 cand_ok10_p6
    (FastTable.all_split _ _ 5 cand_ok10_p7
    (FastTable.all_split _ _ 5 cand_ok10_p8
    (FastTable.all_split _ _ 5 cand_ok10_p9
    (FastTable.all_split _ _ 5 cand_ok10_p10
    (FastTable.all_split _ _ 5 cand_ok10_p11
    (FastTable.all_split _ _ 5 cand_ok10_p12
    (FastTable.all_split _ _ 5 cand_ok10_p13
    (FastTable.all_split _ _ 5 cand_ok10_p14
    (FastTable.all_split _ _ 5 cand_ok10_p15
    (FastTable.all_split _ _ 5 cand_ok10_p16
    cand_ok10_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
