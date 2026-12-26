module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 12 (generated, kernel-checked)

Candidate cross pairs 1080..1169 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok12`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 12. -/
def candK12 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (145,163,0,[]), (145,164,0,[]), (145,166,1,[(0,1,0,1,true),(0,1,0,2,false),(0,1,1,1,true)]),
 (145,167,1,[(0,1,0,2,false),(0,1,1,1,true)]), (145,172,1,[(0,1,0,2,false),(0,1,1,1,true)]), (145,173,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (145,174,1,[(0,1,0,2,false),(0,1,1,1,true)]), (145,175,1,[(0,1,0,2,false),(0,1,1,1,true)]), (145,178,1,[(0,1,0,2,false),(0,1,1,1,true)]),
 (145,180,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (145,181,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]), (145,185,1,[(0,2,1,0,false),(0,2,1,1,true),(0,2,1,2,true)]),
 (145,191,0,[]), (145,192,0,[]), (145,193,0,[]),
 (145,194,0,[]), (145,195,0,[]), (145,196,0,[]),
 (145,197,0,[]), (145,198,0,[]), (145,199,0,[]),
 (145,200,0,[]), (145,201,0,[]), (145,202,0,[]),
 (145,203,0,[]), (145,204,0,[]), (145,205,0,[]),
 (145,206,0,[]), (145,207,0,[]), (145,208,0,[]),
 (145,209,0,[]), (145,210,0,[]), (145,211,0,[]),
 (145,212,0,[]), (145,213,0,[]), (145,214,0,[]),
 (145,215,0,[]), (145,216,0,[]), (145,217,0,[]),
 (145,218,0,[]), (145,219,0,[]), (145,220,0,[]),
 (145,221,0,[]), (145,222,0,[]), (145,223,0,[]),
 (145,224,0,[]), (145,225,0,[]), (145,226,0,[]),
 (145,227,0,[]), (145,228,0,[]), (145,229,0,[]),
 (145,230,0,[]), (145,231,0,[]), (145,232,0,[]),
 (145,233,0,[]), (145,234,0,[]), (145,235,0,[]),
 (145,236,0,[]), (145,237,0,[]), (145,238,0,[]),
 (145,239,0,[]), (145,240,0,[]), (145,241,0,[]),
 (145,242,0,[]), (145,245,0,[]), (145,246,0,[]),
 (145,247,0,[]), (145,248,0,[]), (145,249,0,[]),
 (145,252,0,[]), (145,253,0,[]), (145,254,0,[]),
 (145,255,0,[]), (145,256,0,[]), (145,257,0,[]),
 (145,258,0,[]), (145,259,0,[]), (145,260,0,[]),
 (145,261,0,[]), (145,262,0,[]), (145,263,0,[]),
 (145,264,0,[]), (145,265,0,[]), (145,266,0,[]),
 (145,267,0,[]), (145,268,0,[]), (145,269,0,[]),
 (145,270,0,[]), (145,271,0,[]), (145,272,0,[])
]

private theorem cand_ok12_p0 : (candK12.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p1 : ((candK12.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p2 : (((candK12.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p3 : ((((candK12.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p4 : (((((candK12.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p5 : ((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p6 : (((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p7 : ((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p8 : (((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p9 : ((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p10 : (((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p11 : ((((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p12 : (((((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p13 : ((((((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p14 : (((((((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p15 : ((((((((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p16 : (((((((((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok12_p17 : (((((((((((((((((candK12.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 12.** -/
theorem cand_ok12 : candK12.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok12_p0
    (FastTable.all_split _ _ 5 cand_ok12_p1
    (FastTable.all_split _ _ 5 cand_ok12_p2
    (FastTable.all_split _ _ 5 cand_ok12_p3
    (FastTable.all_split _ _ 5 cand_ok12_p4
    (FastTable.all_split _ _ 5 cand_ok12_p5
    (FastTable.all_split _ _ 5 cand_ok12_p6
    (FastTable.all_split _ _ 5 cand_ok12_p7
    (FastTable.all_split _ _ 5 cand_ok12_p8
    (FastTable.all_split _ _ 5 cand_ok12_p9
    (FastTable.all_split _ _ 5 cand_ok12_p10
    (FastTable.all_split _ _ 5 cand_ok12_p11
    (FastTable.all_split _ _ 5 cand_ok12_p12
    (FastTable.all_split _ _ 5 cand_ok12_p13
    (FastTable.all_split _ _ 5 cand_ok12_p14
    (FastTable.all_split _ _ 5 cand_ok12_p15
    (FastTable.all_split _ _ 5 cand_ok12_p16
    cand_ok12_p17)))))))))))))))))

end ConvexUnfolding.SectionI.CanB
