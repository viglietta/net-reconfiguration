import Bridge.EmitCalc
import Bridge.BitSize

namespace Bridge.Emit.Calc
open Complexity ConvexUnfolding RationalArea SpatialDevelopmentCertificate
variable {X : Type} {w : X → Word} {s : X → SpatialTriangle} {r e : X → Rat}
  {a b c p : X → Q3} {d : X → Apex.Input}

structure Tri (w : X → Word) (s : X → SpatialTriangle) where
  a : Vec w (fun x => (s x).a)
  b : Vec w (fun x => (s x).b)
  c : Vec w (fun x => (s x).c)

def triangle (A : Vec w a) (B : Vec w b) (C : Vec w c) :
    Tri w (fun x => ⟨a x,b x,c x⟩) := ⟨A,B,C⟩

def Tri.rotate (S : Tri w s) (i : Fin 3) :
    Tri w (fun x => Apex.cyclic (s x) i) := by
  match i with
  | 0 => exact ⟨S.b,S.c,S.a⟩
  | 1 => exact ⟨S.c,S.a,S.b⟩
  | 2 => exact ⟨S.a,S.b,S.c⟩

def Tri.u (S : Tri w s) : Vec w (fun x => sideU (s x)) := vsub S.b S.a
def Tri.v (S : Tri w s) : Vec w (fun x => sideV (s x)) := vsub S.c S.a
def Tri.normal (S : Tri w s) (A : Num w r) :
    Vec w (fun x => rationalNormal (sideU (s x)) (sideV (s x)) (r x)) :=
  scale (div (num 1) A) (cross S.u S.v)

def arm (R : Num w r) (E : Num w e) :
    Num w (fun x => Apex.arm (r x) (e x)) :=
  mul R (add (num 2) (div (div E (mul R R)) (num 2)))

def ratio (R : Num w r) (E : Num w e) :
    Num w (fun x => Apex.ratio (r x) (e x)) :=
  let A := arm R E
  div (sub (mul A A) E) (mul (num 2) A)

def diagonal (R : Num w r) (E : Num w e) :
    Num w (fun x => Apex.diagonal (r x) (e x)) :=
  let A := arm R E
  div (add (mul A A) E) (mul (num 2) A)

structure ApexData (w : X → Word) (d : X → Apex.Input) where
  parent : Tri w (fun x => (d x).parent)
  area : Num w (fun x => (d x).area)
  height : Num w (fun x => (d x).height)
  weight : ∀ i, Num w (fun x => (d x).weight i)

def fromPoint (S : Tri w s) (A : Num w r) (P : Vec w p) :
    ApexData w (fun x => BitSize.fromPoint (s x) (r x) (p x)) :=
  let n := S.normal A
  ⟨S,A,dot (vsub P S.a) n,fun i =>
    let q := S.rotate i
    div (dot (cross (vsub q.a P) (vsub q.b P)) n) A⟩

namespace ApexData
variable (D : ApexData w d)

def raw (i : Fin 3) : Num w (fun x => (d x).r i) :=
  div (mul D.area (D.weight i)) D.height

def edge (i : Fin 3) : Num w (fun x => (d x).e i) :=
  let u := (D.parent.rotate i).u
  dot u u

def R (i : Fin 3) : Num w (fun x => (d x).R i) := ratio (D.raw i) (D.edge i)

def total : Num w (fun x => (d x).total) := add (add (D.R 0) (D.R 1)) (D.R 2)

def height' : Num w (fun x => (d x).height') := div D.area D.total

def weight' (i : Fin 3) : Num w (fun x => (d x).weight' i) := div (D.R i) D.total

def doubled (i : Fin 3) : Num w (fun x => (d x).doubled i) :=
  mul D.height' (diagonal (D.raw i) (D.edge i))

def normal : Vec w (fun x => (d x).normal) := D.parent.normal D.area

def coordinate {a b c n : X → Rat} (A : Num w a) (B : Num w b) (C : Num w c) (N : Num w n) :
    Num w (fun x => (d x).weight' 0 * a x + (d x).weight' 1 * b x +
      (d x).weight' 2 * c x + (d x).height' * n x) :=
  add (add (add (mul (D.weight' 0) A) (mul (D.weight' 1) B)) (mul (D.weight' 2) C))
    (mul D.height' N)

def tip : Vec w (fun x => (d x).tip) :=
  vec (D.coordinate (vx D.parent.a) (vx D.parent.b) (vx D.parent.c) (vx D.normal))
      (D.coordinate (vy D.parent.a) (vy D.parent.b) (vy D.parent.c) (vy D.normal))
      (D.coordinate (vz D.parent.a) (vz D.parent.b) (vz D.parent.c) (vz D.normal))

end ApexData
end Bridge.Emit.Calc
