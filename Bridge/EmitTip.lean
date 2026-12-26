import Bridge.EmitColumn

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

open RationalArea (Q3)
open SectionF.SupportingPlaneProgram (RepresentsPoint)
open SectionI.Reg (ratWord_represents)
variable {f g h j k : Word → Word}

def pointWord (v : Q3) := pairWords (ratWord v.x) (pairWords (ratWord v.y) (ratWord v.z))
def points (vs : List Q3) := encodeList (vs.map pointWord)

theorem represents (v : Q3) : RepresentsPoint (pointWord v) v := by
  simp only [RepresentsPoint,pointWord,firstWord_pair,secondWord_pair]
  exact ⟨ratWord_represents _,ratWord_represents _,ratWord_represents _⟩

def alpha (x z : Word) := Q.div (Q.sub (firstWord x) (firstWord z)) (ratWord 4)
def beta (x z : Word) := Q.div (Q.sub (ratWord 1) (alpha x z)) (ratWord 2)
def denominator (x z : Word) := Q.mul (Q.mul (Q.mul (Q.sub (firstWord x) (firstWord z))
  (alpha x z)) (beta x z)) (beta x z)
def rise (p q u x z : Word) :=
  Q.mul (factor q) (Q.round (Q.mul (denominator x z) u) (p ++ p ++ p))

theorem alpha_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => alpha (f w) (g w)) :=
  Q.div_poly (Q.sub_poly (polyTime_comp firstWord_polyTime hf)
    (polyTime_comp firstWord_polyTime hg)) (const_poly _)

theorem beta_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => beta (f w) (g w)) :=
  Q.div_poly (Q.sub_poly (const_poly _) (alpha_poly hf hg)) (const_poly _)

theorem denominator_poly (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => denominator (f w) (g w)) :=
  Q.mul_poly (Q.mul_poly (Q.mul_poly (Q.sub_poly (polyTime_comp firstWord_polyTime hf)
    (polyTime_comp firstWord_polyTime hg)) (alpha_poly hf hg)) (beta_poly hf hg)) (beta_poly hf hg)

theorem rise_poly (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h)
    (hj : PolyTime j) (hk : PolyTime k) :
    PolyTime (fun w => rise (f w) (g w) (h w) (j w) (k w)) :=
  Q.mul_poly (polyTime_comp (g:=factor) factor_poly hg)
    (Q.round_poly (Q.mul_poly (denominator_poly hj hk) hh) (cat_poly (cat_poly hf hf) hf))

theorem beta_spec (x z : Sample) :
    beta (sample x) (sample z) = ratWord (ExtraAngle.beta x.1 z.1) := by
  simp only [beta,alpha,sample,firstWord_pair,Q.sub_spec,Q.div_spec]
  rfl

theorem rise_spec (p q : Word) (u : Rat) (x z : Sample) :
    rise p q (ratWord u) (sample x) (sample z) =
      ratWord (Chain.Patch.scale q.length * Chain.Split.lift x.1 z.1 u p.length) := by
  simp only [rise,factor_spec,denominator,beta_spec]
  simp only [alpha,sample,firstWord_pair,Q.sub_spec,
    Q.div_spec,Q.mul_spec,Q.round_spec,List.length_append]
  rw [show p.length+p.length+p.length = 3*p.length by omega]
  rfl

def tip (x z r : Word) :=
  let b := beta x z
  pairWords b (pairWords (Q.mul b (Q.add (firstWord x) (firstWord z)))
    (Q.add (Q.mul b (Q.add (secondWord x) (secondWord z))) r))

theorem tip_poly (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime (fun w => tip (f w) (g w) (h w)) := by
  have b := beta_poly hf hg
  exact pair_poly b (pair_poly (Q.mul_poly b (Q.add_poly (polyTime_comp firstWord_polyTime hf)
    (polyTime_comp firstWord_polyTime hg))) (Q.add_poly (Q.mul_poly b
      (Q.add_poly (polyTime_comp secondWord_polyTime hf) (polyTime_comp secondWord_polyTime hg))) hh))

theorem tip_spec (x z : Sample) (r : Rat) :
    tip (sample x) (sample z) (ratWord r) = pointWord (Chain.Faces.tip x z r) := by
  have h : ExtraAngle.extra x.1 z.1 =
      (ExtraAngle.beta x.1 z.1, ExtraAngle.beta x.1 z.1*(x.1+z.1)) := by
    apply Prod.ext <;>
      simp only [ExtraAngle.extra,ExtraAngle.add,ExtraAngle.scale,ExtraAngle.column,ExtraAngle.L] <;>
      grind
  simp only [tip,beta_spec]
  simp only [sample,firstWord_pair,secondWord_pair,Q.add_spec,Q.mul_spec,
    pointWord,Chain.Faces.tip,h]

end Bridge.Emit
