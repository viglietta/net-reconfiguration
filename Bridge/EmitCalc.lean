import Bridge.EmitTip

namespace Bridge.Emit
open Complexity ConvexUnfolding GateInit RationalArea
open SectionE.RegisteredPairMaps
open SectionI.Reg (ratWord)

structure Calc {X : Type} (source target : X → Word) where
  run : Word → Word
  poly : PolyTime run
  spec : ∀ x, run (source x) = target x

namespace Calc
variable {X : Type} {w u v : X → Word}

def read (w : X → Word) : Calc w w := ⟨fun x => x,polyTime_id,fun _ => rfl⟩

def constant (t : Word) : Calc w (fun _ => t) := ⟨fun _ => t,const_poly _,fun _ => rfl⟩

def pair (a : Calc w u) (b : Calc w v) : Calc w (fun x => pairWords (u x) (v x)) where
  run x := pairWords (a.run x) (b.run x)
  poly := pair_poly a.poly b.poly
  spec x := by rw [a.spec,b.spec]

def first (a : Calc w (fun x => pairWords (u x) (v x))) : Calc w u where
  run x := firstWord (a.run x)
  poly := polyTime_comp firstWord_polyTime a.poly
  spec x := by rw [a.spec,firstWord_pair]

def second (a : Calc w (fun x => pairWords (u x) (v x))) : Calc w v where
  run x := secondWord (a.run x)
  poly := polyTime_comp secondWord_polyTime a.poly
  spec x := by rw [a.spec,secondWord_pair]

abbrev Num (w : X → Word) (a : X → Rat) := Calc w (fun x => ratWord (a x))
abbrev Vec (w : X → Word) (a : X → Q3) := Calc w (fun x => pointWord (a x))

variable {a b c : X → Rat} {p q : X → Q3}

def num (k : Rat) : Num w (fun _ => k) := constant (ratWord k)

def add (f : Num w a) (g : Num w b) : Num w (fun x => a x + b x) where
  run x := Q.add (f.run x) (g.run x)
  poly := Q.add_poly f.poly g.poly
  spec x := by rw [f.spec,g.spec,Q.add_spec]

def sub (f : Num w a) (g : Num w b) : Num w (fun x => a x - b x) where
  run x := Q.sub (f.run x) (g.run x)
  poly := Q.sub_poly f.poly g.poly
  spec x := by rw [f.spec,g.spec,Q.sub_spec]

def mul (f : Num w a) (g : Num w b) : Num w (fun x => a x * b x) where
  run x := Q.mul (f.run x) (g.run x)
  poly := Q.mul_poly f.poly g.poly
  spec x := by rw [f.spec,g.spec,Q.mul_spec]

def div (f : Num w a) (g : Num w b) : Num w (fun x => a x / b x) where
  run x := Q.div (f.run x) (g.run x)
  poly := Q.div_poly f.poly g.poly
  spec x := by rw [f.spec,g.spec,Q.div_spec]

def vec (f : Num w a) (g : Num w b) (h : Num w c) :
    Vec w (fun x => ⟨a x,b x,c x⟩) := pair f (pair g h)

def vx (f : Vec w p) : Num w (fun x => (p x).x) where
  run x := firstWord (f.run x)
  poly := polyTime_comp firstWord_polyTime f.poly
  spec x := by rw [f.spec,pointWord,firstWord_pair]

def vy (f : Vec w p) : Num w (fun x => (p x).y) where
  run x := firstWord (secondWord (f.run x))
  poly := polyTime_comp firstWord_polyTime (polyTime_comp secondWord_polyTime f.poly)
  spec x := by rw [f.spec,pointWord,secondWord_pair,firstWord_pair]

def vz (f : Vec w p) : Num w (fun x => (p x).z) where
  run x := secondWord (secondWord (f.run x))
  poly := polyTime_comp secondWord_polyTime (polyTime_comp secondWord_polyTime f.poly)
  spec x := by rw [f.spec,pointWord,secondWord_pair,secondWord_pair]

def vsub (f : Vec w p) (g : Vec w q) : Vec w (fun x => sub3 (p x) (q x)) :=
  vec (sub (vx f) (vx g)) (sub (vy f) (vy g)) (sub (vz f) (vz g))

def scale (k : Num w a) (f : Vec w p) : Vec w (fun x => scale3 (a x) (p x)) :=
  vec (mul k (vx f)) (mul k (vy f)) (mul k (vz f))

def dot (f : Vec w p) (g : Vec w q) : Num w (fun x => dot3 (p x) (q x)) :=
  add (add (mul (vx f) (vx g)) (mul (vy f) (vy g))) (mul (vz f) (vz g))

def cross (f : Vec w p) (g : Vec w q) : Vec w (fun x => cross3 (p x) (q x)) :=
  vec (sub (mul (vy f) (vz g)) (mul (vz f) (vy g)))
    (sub (mul (vz f) (vx g)) (mul (vx f) (vz g)))
    (sub (mul (vx f) (vy g)) (mul (vy f) (vx g)))

end Calc
end Bridge.Emit
