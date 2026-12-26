import Bridge.EmitCorrect
import Bridge.EmitApex
import Bridge.EmitLine

namespace Bridge.Emit.Calc
open Complexity ConvexUnfolding RationalArea
open SectionC.SourceReferenceGradients
open SectionI.Reg (ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {t : X → Rat} {u a x b : X → Sample} {v : X → Q3}

abbrev Pair (w : X → Word) (a : X → Sample) := Calc w (fun i => sample (a i))

def fst (A : Pair w a) : Num w (fun i => (a i).1) where
  run y := firstWord (A.run y)
  poly := polyTime_comp firstWord_polyTime A.poly
  spec i := by rw [A.spec,sample,firstWord_pair]

def snd (A : Pair w a) : Num w (fun i => (a i).2) where
  run y := secondWord (A.run y)
  poly := polyTime_comp secondWord_polyTime A.poly
  spec i := by rw [A.spec,sample,secondWord_pair]

def neg (T : Num w t) : Num w (fun i => -(t i)) where
  run y := Q.sub (ratWord 0) (T.run y)
  poly := Q.sub_poly (GateInit.const_poly _) T.poly
  spec i := by rw [T.spec,Q.sub_spec,show 0-t i = -(t i) by grind]

structure Parameters (w : X → Word) (g : X → Correct.Line) where
  slope : Num w (fun i => (g i).m)
  intercept : Num w (fun i => (g i).c)

def through (A : Pair w a) (B : Pair w x) :
    Parameters w (fun i => Correct.through (a i) (x i)) :=
  let half := num (w:=w) (1/2)
  let d := sub (mul half (fst B)) (mul (fst A) half)
  let c := div (sub (mul (neg (snd A)) (fst B)) (mul (fst A) (neg (snd B)))) d
  let m := div (sub (mul half (neg (snd B))) (mul (neg (snd A)) half)) d
  ⟨neg m,div (neg c) (num 2)⟩

def junction (T : Num w t) (A : Pair w a) (B : Pair w x) (C : Pair w b) :
    Vec w (fun i => Correct.junction (t i) (a i) (x i) (b i)) :=
  let g := through A B
  let h := through B C
  let y := lineMeet T g.slope g.intercept h.slope h.intercept
  linePoint T g.slope g.intercept y

def squeeze (T : Num w t) (V : Vec w v) : Vec w (fun i => Correct.squeeze (t i) (v i)) :=
  vec (vx V) (vy V) (mul T (vz V))

def peak {p r : X → Q3} (T : Num w t) (A : Pair w a) (B : Pair w x)
    (P : Vec w p) (R : Vec w r) (V : Vec w v) :
    Vec w (fun i => (Correct.split (t i) (a i) (x i) (p i) (r i) (v i)).tip) :=
  let g := through A B
  let area := lineArea T g.slope g.intercept (vy R) (vy P)
  let left : Vec w (fun _ => SectionC.SourceCurvatureCycle.origin) := constant (pointWord _)
  (fromPoint (triangle left R P) area (squeeze T V)).tip

structure Window where
  t : Rat
  u : Sample
  a : Sample
  x : Sample
  b : Sample
  tip : Q3

def Window.word (r : Window) :=
  pairWords (ratWord r.t) (pairWords (sample r.u) (pairWords (sample r.a)
    (pairWords (sample r.x) (pairWords (sample r.b) (pointWord r.tip)))))

def Window.current (r : Window) := Correct.junction r.t r.a r.x r.b
def Window.inserted (r : Window) :=
  (Correct.split r.t r.a r.x (Correct.junction r.t r.u r.a r.x) r.current r.tip).tip

def corrected : Calc Window.word
    (fun r => pairWords (pointWord r.current) (pointWord r.inserted)) := by
  let R := read Window.word
  let T : Num Window.word Window.t := first R
  let U : Pair Window.word Window.u := first (second R)
  let A : Pair Window.word Window.a := first (second (second R))
  let B : Pair Window.word Window.x := first (second (second (second R)))
  let C : Pair Window.word Window.b := first (second (second (second (second R))))
  let V : Vec Window.word Window.tip := second (second (second (second (second R))))
  let P := junction T U A B
  let S := junction T A B C
  exact pair S (peak T A B P S V)

end Bridge.Emit.Calc
