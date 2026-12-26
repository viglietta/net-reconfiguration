module

public import ConvexUnfolding.Util.ListSplit
public import ConvexUnfolding.Nets.Canonical.X1FlatFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): candidate pairs, chunk 20 (generated, kernel-checked)

Candidate cross pairs 1800..1852 of the 1853 (B face `g`, A face `f` whose bounding box is not
strictly separated from `g`'s, expected contact kind and rows), and the kernel check `cand_ok20`
that EXT's `classifyPair` on the recorded triangles gives exactly the expected contact.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000 in
/-- Candidate pairs `(g, f, kind, rows)`, chunk 20. -/
def candK20 : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) := [
 (250,223,0,[]), (250,233,1,[(1,0,0,1,false),(1,0,1,2,true)]), (250,247,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (250,248,2,[(1,2,0,0,false),(0,0,0,0,false)]), (250,249,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (250,252,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (250,253,1,[(0,0,0,0,false),(0,0,1,2,true)]), (250,254,1,[(0,0,0,0,false),(0,0,1,2,true)]), (250,255,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (250,256,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (250,257,1,[(0,0,0,0,false),(0,0,1,2,true)]), (250,258,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (250,259,1,[(0,0,0,0,false),(0,0,1,2,true)]), (250,260,1,[(0,0,0,0,false),(0,0,1,2,true)]), (250,261,0,[]),
 (250,262,0,[]), (250,263,0,[]), (250,264,0,[]),
 (250,278,0,[]), (251,173,0,[]), (251,178,0,[]),
 (251,222,1,[(2,0,0,0,true),(2,0,0,1,false),(2,0,0,2,false)]), (251,223,0,[]), (251,233,1,[(1,0,0,1,false),(1,0,1,2,true)]),
 (251,247,1,[(0,0,0,0,false),(0,0,1,2,true)]), (251,248,1,[(0,0,0,0,false),(0,0,1,2,true)]), (251,249,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]),
 (251,252,1,[(0,0,0,0,false),(0,0,1,2,true)]), (251,253,1,[(0,0,0,0,false),(0,0,1,2,true)]), (251,254,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (251,255,1,[(0,0,0,0,false),(0,0,1,2,true)]), (251,256,1,[(0,0,0,0,false),(0,0,0,1,true),(0,0,1,2,true)]), (251,257,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (251,258,1,[(0,0,0,0,false),(0,0,1,2,true)]), (251,259,1,[(0,0,0,0,false),(0,0,1,2,true)]), (251,260,1,[(0,0,0,0,false),(0,0,1,2,true)]),
 (251,261,0,[]), (251,262,0,[]), (251,263,0,[]),
 (251,264,0,[]), (251,278,0,[]), (273,222,0,[]),
 (274,222,0,[]), (277,173,0,[]), (277,178,1,[(2,0,0,0,true),(2,0,0,1,false),(2,0,0,2,false)]),
 (277,223,0,[]), (277,247,0,[]), (277,248,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true)]),
 (277,256,0,[]), (277,261,0,[]), (277,262,0,[]),
 (277,263,0,[]), (277,264,0,[])
]

private theorem cand_ok20_p0 : (candK20.take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p1 : ((candK20.drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p2 : (((candK20.drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p3 : ((((candK20.drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p4 : (((((candK20.drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p5 : ((((((candK20.drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p6 : (((((((candK20.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p7 : ((((((((candK20.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p8 : (((((((((candK20.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p9 : ((((((((((candK20.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

private theorem cand_ok20_p10 : ((((((((((candK20.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).all candCheck1=true := by
  rw [← candCheck1F_eq]; decide +kernel

/-- **Kernel check, chunk 20.** -/
theorem cand_ok20 : candK20.all candCheck1=true :=
  (FastTable.all_split _ _ 5 cand_ok20_p0
    (FastTable.all_split _ _ 5 cand_ok20_p1
    (FastTable.all_split _ _ 5 cand_ok20_p2
    (FastTable.all_split _ _ 5 cand_ok20_p3
    (FastTable.all_split _ _ 5 cand_ok20_p4
    (FastTable.all_split _ _ 5 cand_ok20_p5
    (FastTable.all_split _ _ 5 cand_ok20_p6
    (FastTable.all_split _ _ 5 cand_ok20_p7
    (FastTable.all_split _ _ 5 cand_ok20_p8
    (FastTable.all_split _ _ 5 cand_ok20_p9
    cand_ok20_p10))))))))))

end ConvexUnfolding.SectionI.CanB
