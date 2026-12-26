module
public import ConvexUnfolding.Nets.Canonical.WNearData
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.IdentCore
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.IdentData

theorem hit_eq (i : Nat) (pages : ∀ k, k<342 → pageOK k=true) :
    hit i=((coreA i).1,(coreA i).2.1) := by
  unfold hit
  split
  · rename_i hi
    have known := of_decide_eq_true (pages (i/64) (by omega))
    have value := congrArg (fun t : List (Nat × Nat) => (t[i%64]?).getD (0,0)) known
    rw [coreA_eq_lk]
    change _=extract (lk 0 coreAT i)
    simp only [Array.getElem?_toList,List.getElem?_map] at value
    rw [value]
    unfold lk
    simp only [List.getD_eq_getElem?_getD]
    generalize (coreAT[i/64]?.getD [])[i%64]?=x
    cases x <;> rfl
  · rfl

def corner (i k : Nat) : IPt :=
  let t := triangle i
  if k=0 then t.1 else if k=1 then t.2.1 else t.2.2

theorem corner_eq (i k : Nat) (ok : ∀ j, j<1750 → triangleOK j=true) :
    corner i k=pt (cid fcA i k) := by
  have eqv : triangle i=physical i := by
    by_cases h : i<1750
    · exact of_decide_eq_true (ok i h)
    · simp only [triangle,if_neg h]
  unfold corner
  rw [eqv]
  by_cases h : k=0
  · subst k; rfl
  by_cases h1 : k=1
  · subst k; rfl
  simp [h,h1,physical,cid,cornerId]

def axis (a b q : Nat) : IPt :=
  if q=0 then (1,0) else if q=1 then (-1,0) else
    let tag := q-2
    let who := if tag/6=0 then a else b
    let k := tag/2%3
    let p := corner who k
    let t := corner who ((k+1)%3)
    if tag%2=0 then (t.1-p.1,t.2-p.2) else (p.1-t.1,p.2-t.2)

def near (a b q : Nat) : Bool :=
  if q<14 then
    let u := axis a b q
    (List.range 3).all (fun k => (List.range 3).all (fun l =>
      decide (0<isd u (corner a k) (corner b l))))
  else
    let h := q-14
    let c := hit h
    decide (h<21839 ∧ ((c.1=a ∧ c.2=b) ∨ (c.1=b ∧ c.2=a)))

theorem near_of_checks (a b q : Nat) (faces : ∀ j, j<1750 → triangleOK j=true)
    (pages : ∀ k, k<342 → pageOK k=true) : near a b q=wNear fcA coreA 21839 a b q := by
  simp only [near,wNear,axis,wNearAxis,fun i k => corner_eq i k faces,fun i => hit_eq i pages]


theorem interval_join {p : Nat → Bool} (a m n : Nat)
    (left : (List.range' a m).all p=true) (right : (List.range' (a+m) n).all p=true) :
    (List.range' a (m+n)).all p=true := by
  rw [←List.range'_append_1,List.all_append,left,right]
  rfl

end ConvexUnfolding.SectionJ.Canonical.NearGeometry
