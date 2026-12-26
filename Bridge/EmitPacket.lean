import Bridge.EmitJoint
import Bridge.EmitOrdered

namespace Bridge.Emit.Physical
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)
open RationalArea (Q3)
open Padded (Point)
open Chain.Patch (point mark window)

variable {f g h : Word → Word}

def chooseEmpty (w a b : Word) : Word := if w = [] then a else b

theorem chooseEmpty_poly (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime (fun x => chooseEmpty (f x) (g x) (h x)) := by
  refine polyTime_congr (fun w => ?_) (cond_poly (eq_poly hf (const_poly [])) hg hh)
  simp [chooseEmpty]

theorem nonempty (a b : Word) : pairWords a b ≠ [] := by
  intro eq
  have h := congrArg List.length eq
  rw [pairWords_length,List.length_nil] at h
  omega

def nextSample (xs : Word) := chooseEmpty xs (sample (0,0)) (firstWord xs)

theorem nextSample_poly : PolyTime nextSample :=
  chooseEmpty_poly polyTime_id (const_poly _) firstWord_polyTime

theorem nextSample_spec (xs : List Sample) :
    nextSample (samples xs) = sample (xs.headD (0,0)) := by
  cases xs with
  | nil => rfl
  | cons a xs => rw [nextSample,chooseEmpty,samples_cons,ite_eq_right (nonempty _ _),firstWord_pair]; rfl

def packet (t xs ys : Word) :=
  let prev := secondWord xs
  let cur := secondWord prev
  let data := pairWords t (pairWords (firstWord xs) (pairWords (firstWord prev)
    (pairWords (firstWord cur) (pairWords (nextSample (secondWord cur))
      (chooseEmpty ys (pointWord LineCorrection.L) (firstWord ys))))))
  let value := Calc.corrected.run data
  pairWords (firstWord value) (chooseEmpty ys [] (pairWords (secondWord value) []))

theorem packet_poly (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime (fun w => packet (f w) (g w) (h w)) := by
  have prev := polyTime_comp secondWord_polyTime hg
  have cur := polyTime_comp secondWord_polyTime prev
  have dt := pair_poly hf (pair_poly (polyTime_comp firstWord_polyTime hg)
    (pair_poly (polyTime_comp firstWord_polyTime prev) (pair_poly (polyTime_comp firstWord_polyTime cur)
      (pair_poly (polyTime_comp (g:=nextSample) nextSample_poly (polyTime_comp secondWord_polyTime cur))
        (chooseEmpty_poly hh (const_poly (pointWord LineCorrection.L))
          (polyTime_comp firstWord_polyTime hh))))))
  have value := polyTime_comp (g:=Calc.corrected.run) Calc.corrected.poly dt
  exact pair_poly (polyTime_comp firstWord_polyTime value)
    (chooseEmpty_poly hh (const_poly []) (pair_poly (polyTime_comp secondWord_polyTime value) (const_poly [])))

theorem packet_plain (t : Rat) (u a x : Sample) (cs : List Sample) :
    packet (ratWord t) (samples (u::a::x::cs)) [] =
    points [Correct.junction t a x (cs.headD (0,0))] := by
  rw [samples_cons,samples_cons,samples_cons]
  simp only [packet,secondWord_pair,firstWord_pair,nextSample_spec,chooseEmpty,ite_true]
  have e := Calc.corrected.spec ⟨t,u,a,x,cs.headD (0,0),LineCorrection.L⟩
  rw [Calc.Window.word] at e
  rw [e,firstWord_pair]
  rfl

theorem packet_extra (t : Rat) (u a x b : Sample) (cs : List Sample) (v : Q3) :
    let current := Correct.junction t a x b
    packet (ratWord t) (samples (u::a::x::b::cs)) (points [v]) =
    points [current,(Correct.split t a x (Correct.junction t u a x) current v).tip] := by
  have yy : points [v] = pairWords (pointWord v) [] := rfl
  rw [yy,samples_cons,samples_cons,samples_cons]
  simp only [packet,secondWord_pair,firstWord_pair,nextSample_spec,List.headD_cons,chooseEmpty,
    ite_eq_right (nonempty _ _)]
  have e := Calc.corrected.spec ⟨t,u,a,x,b,v⟩
  rw [Calc.Window.word] at e
  rw [e,firstWord_pair,secondWord_pair]
  rfl

end Bridge.Emit.Physical
