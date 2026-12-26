module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer determinant checks on the whole source coordinate interval

Only the two column ordinates vary. Every signed comparison is affine in
those ordinates, so its minimum over their rectangle is exact.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

structure LinearY where
  c : Int
  u : Int
  v : Int

structure Column where
  x : Int
  y : LinearY

def constantPt (x y : Int) : Column := ⟨x,y,0,0⟩
def site (w : Nat) : Column :=
  match w with
  | 0 => constantPt 0 0
  | 1 => constantPt integerDen 0
  | 2 => constantPt (integerDen/2) topInt
  | 3 => constantPt (integerDen/2) centerInt
  | 4 => ⟨integerDen/2,lowerInt,centerInt-lowerInt,0⟩
  | _ => ⟨integerDen/2,lowerInt,0,centerInt-lowerInt⟩

def shape : Nat → Nat × Nat × Nat
  | 0 => (2,0,3)
  | 1 => (1,2,3)
  | 2 => (4,0,5)
  | 3 => (1,4,5)
  | _ => (0,1,5)

def at3 {α : Type} (t : α × α × α) (i : Nat) := if i=0 then t.1 else if i=1 then t.2.1 else t.2.2

def tabLabels (f : Nat) := lk 64 CF (0,0,0) f

def extPt (j w : Nat) : Column :=
  let p := footprintI j w
  constantPt (3125*p.1) (3125*p.2)

def testLine (a b c w : Column) : LinearY :=
  let dx := b.x-a.x
  let dz := w.x-c.x
  ⟨dx*(w.y.c-c.y.c)-dz*(b.y.c-a.y.c),dx*(w.y.u-c.y.u)-dz*(b.y.u-a.y.u),
   dx*(w.y.v-c.y.v)-dz*(b.y.v-a.y.v)⟩

def signLine (pos : Bool) (s : LinearY) : LinearY :=
  if pos then s else ⟨-s.c,-s.u,-s.v⟩

def positive (s : LinearY) : Bool := decide (0<s.c+min 0 s.u+min 0 s.v)

def exteriorRow (i : Nat) := if i<561 then (6,i) else ((i-561)/1236,561+(i-561)%1236)

def encodeRow (j f : Nat) := if j=6 then f else 561+j*1236+(f-561)

def axisCode (row k : Nat) :=
  let n := row*5+k
  ((FastTable.ag codes (n/128)).getD 0 >>> (4*(n%128))) % 16

def commonRoot (s e : Nat × Nat × Nat) : Bool :=
  [s.1,s.2.1,s.2.2].any fun v => decide (v<3) && (v==e.1 || v==e.2.1 || v==e.2.2)

def oneCheck (i k : Nat) : Bool :=
  let place := exteriorRow i
  let labels := tabLabels place.2
  let S := fun h => site (at3 (shape k) h)
  let E := fun h => extPt place.1 (at3 labels h)
  let code := axisCode i k
  if code=15 then commonRoot (shape k) labels
  else
    let A := if code<3 then E else S
    let B := if code<3 then S else E
    let a := code%3
    decide (code<6) && [0,1,2].all (fun h => positive (signLine false
      (testLine (A a) (A ((a+1)%3)) (A a) (B h))))

def rowCheck (i : Nat) := [0,1,2,3,4].all (oneCheck i)

end ConvexUnfolding.SectionK.MixedFaces
