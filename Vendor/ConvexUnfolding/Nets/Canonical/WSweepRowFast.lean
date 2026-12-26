module

public import ConvexUnfolding.Nets.Canonical.WSweepPagesFast
public import ConvexUnfolding.Nets.Canonical.WSweepBoxSound
public import ConvexUnfolding.Nets.Canonical.WNearTransfer

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sweep rows read from indexed pages

`rowF` and `nearF` are `SweepBox.row` and `NearGeometry.near` with every page lookup done in the
literal trees of `ConvexUnfolding.Nets.Canonical.WSweepFastT` instead of literal arrays; `rowF_eq` and `nearF_eq` prove
them equal to the originals.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical.SweepFast

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.IdentCore
open ConvexUnfolding.SectionJ.Canonical

noncomputable section

def nextF (c k : Nat) := (wordF (SweepBox.base c+k/16) >>> (16*(k%16)))%65536

/-- `SweepBox.row` from the indexed pages. -/
def rowF (near : Nat → Nat → Nat → Bool) (i : Nat) : Bool :=
  let c := codeF i
  (List.range' (i+1) (SweepBox.cut c-(i+1))).all fun j =>
    let d := codeF j
    let q := nextF c (j-i-1)
    if q=0 then decide (SweepBox.top c<SweepBox.bottom d)
    else if q=1 then decide (SweepBox.top d<SweepBox.bottom c)
    else near (SweepBox.face c) (SweepBox.face d) q

theorem rowF_eq : rowF = SweepBox.row := by
  funext near i
  unfold rowF nextF SweepBox.row SweepBox.next
  rw [codeF_eq, wordF_eq]

/-- `NearGeometry.triangle` from the indexed pages. -/
def triangleF (i : Nat) : IPt × IPt × IPt :=
  if i<1750 then FastTable.lkc 8 default triT i else NearGeometry.physical i

/-- `NearGeometry.hit` from the indexed pages. -/
def hitF (i : Nat) : Nat × Nat :=
  if i<21839 then FastTable.lkc 64 (0,0) hitT i else ((coreA i).1,(coreA i).2.1)

theorem triangleF_eq : triangleF = NearGeometry.triangle := by
  funext i
  unfold triangleF NearGeometry.triangle
  split
  · rw [triT_eq, FastTable.lkc_ofChunks, lookup_pages _ _ _ _ _ (Or.inl (by omega))]
  · rfl

theorem hitF_eq : hitF = NearGeometry.hit := by
  funext i
  unfold hitF NearGeometry.hit
  split
  · rw [hitT_eq, FastTable.lkc_ofChunks, lookup_pages _ _ _ _ _ (Or.inl (by omega))]
  · rfl

def cornerF (i k : Nat) : IPt :=
  let t := triangleF i
  if k=0 then t.1 else if k=1 then t.2.1 else t.2.2

def axisF (a b q : Nat) : IPt :=
  if q=0 then (1,0) else if q=1 then (-1,0) else
    let tag := q-2
    let who := if tag/6=0 then a else b
    let k := tag/2%3
    let p := cornerF who k
    let t := cornerF who ((k+1)%3)
    if tag%2=0 then (t.1-p.1,t.2-p.2) else (p.1-t.1,p.2-t.2)

/-- `NearGeometry.near` from the indexed pages. -/
def nearF (a b q : Nat) : Bool :=
  if q<14 then
    let u := axisF a b q
    (List.range 3).all (fun k => (List.range 3).all (fun l =>
      decide (0<isd u (cornerF a k) (cornerF b l))))
  else
    let h := q-14
    let c := hitF h
    decide (h<21839 ∧ ((c.1=a ∧ c.2=b) ∨ (c.1=b ∧ c.2=a)))

theorem nearF_eq : nearF = NearGeometry.near := by
  funext a b q
  unfold nearF NearGeometry.near axisF NearGeometry.axis cornerF NearGeometry.corner
  rw [triangleF_eq, hitF_eq]

end

end ConvexUnfolding.SectionJ.Canonical.SweepFast
