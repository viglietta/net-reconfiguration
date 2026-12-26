import Bridge.EmitCalc
import Bridge.LineCorrection

namespace Bridge.Emit.Calc
open Complexity ConvexUnfolding RationalArea
variable {X : Type} {w : X → Word} {t m c n d y z : X → Rat}

def lineA (T : Num w t) (M : Num w m) (C : Num w c) :
    Num w (fun x => LineCorrection.a (t x) (m x) (c x)) :=
  div (mul (mul T T) (add (mul M M) (mul (mul (num 4) C) C))) (num 4)

def lineK (Y : Num w y) : Num w (fun x => LineCorrection.k (y x)) :=
  let f := sub (num 1) Y
  mul (mul Y f) f

def lineS (T : Num w t) (M : Num w m) (C : Num w c) :
    Num w (fun x => LineCorrection.s (LineCorrection.a (t x) (m x) (c x))) :=
  let a := lineA T M C
  div (sub (num 1) a) (sub (num 1) (lineK a))

def lineMeet (T : Num w t) (M : Num w m) (C : Num w c) (N : Num w n) (D : Num w d) :
    Num w (fun x => LineCorrection.meet (t x) (m x) (c x) (n x) (d x)) :=
  let s := lineS T M C
  let r := lineS T N D
  div (sub (mul s C) (mul r D)) (sub (mul r N) (mul s M))

def linePoint (T : Num w t) (M : Num w m) (C : Num w c) (Y : Num w y) :
    Vec w (fun x => LineCorrection.pt (t x) (m x) (c x) (y x)) :=
  vec (num (1/2)) Y (mul (mul T (lineS T M C)) (add (mul M Y) C))

def lineArea (T : Num w t) (M : Num w m) (C : Num w c) (Y : Num w y) (Z : Num w z) :
    Num w (fun x => LineCorrection.fanArea (t x) (m x) (c x) (y x) (z x)) :=
  let k := lineK (lineA T M C)
  div (mul (sub Z Y) (div (add (num 1) k) (sub (num 1) k))) (num 2)

end Bridge.Emit.Calc
