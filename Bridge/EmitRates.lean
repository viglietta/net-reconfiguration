import Bridge.EmitSlope

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

def firstY (w : Word) := firstWord (firstWord w)

theorem firstY_poly : PolyTime firstY :=
  polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime

theorem firstY_spec (a : Sample) (xs : List Sample) :
    firstY (samples (a::xs)) = ratWord a.1 := by
  rw [firstY,samples_cons,firstWord_pair,sample,firstWord_pair]

def oneIncrement (p z v : Word) :=
  Q.mul (Q.sub (Q.div (ratWord 1) (firstY (secondWord v))) (Q.div (ratWord 1) (firstY v)))
    (Q.mul z (curve p (secondWord v)))

theorem oneIncrement_poly {f g h : Word → Word} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime h) : PolyTime (fun w => oneIncrement (f w) (g w) (h w)) := by
  have sv := polyTime_comp (g:=secondWord) secondWord_polyTime hh
  exact Q.mul_poly (Q.sub_poly
    (Q.div_poly (const_poly _) (polyTime_comp (g:=firstY) firstY_poly sv))
    (Q.div_poly (const_poly _) (polyTime_comp (g:=firstY) firstY_poly hh)))
    (Q.mul_poly hg (curve_poly hf sv))

theorem oneIncrement_spec (p : Word) (z : Rat) (a x : Sample) (xs : List Sample) :
    oneIncrement p (ratWord z) (samples (a::x::xs)) =
      ratWord (increment p.length z a x xs) := by
  rw [oneIncrement,firstY_spec a,samples_cons,secondWord_pair,firstY_spec,curve_spec,
    Q.div_spec,Q.div_spec,Q.sub_spec,Q.mul_spec,Q.mul_spec]
  rfl

def incrementAt (w : Word) :=
  let ctx := firstWord w
  oneIncrement (firstWord (firstWord ctx)) (secondWord (firstWord ctx))
    (dropWord (pairWords (secondWord ctx) (secondWord w)))

theorem incrementAt_poly : PolyTime incrementAt := by
  have pc := polyTime_comp firstWord_polyTime firstWord_polyTime
  exact oneIncrement_poly (polyTime_comp firstWord_polyTime pc)
    (polyTime_comp secondWord_polyTime pc) (polyTime_comp (g:=dropWord) dropWord_polyTime
      (pair_poly (polyTime_comp secondWord_polyTime firstWord_polyTime) secondWord_polyTime))

theorem list_rates (p : Word) (z : Rat) (a : Sample) (xs : List Sample) :
    (List.range xs.length).map
      (fun i => oneIncrement p (ratWord z) (samples ((a::xs).drop i))) =
    (rates p.length z a xs).map ratWord := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,rates,List.map_cons]
    simp only [Function.comp_def,List.drop_zero,List.drop_succ_cons,oneIncrement_spec,ih]

def increments (p z a xs : Word) :=
  across incrementAt (fun _ => pairWords (pairWords p z) (pairWords a xs))
    indices xs

theorem increments_poly {f g h k : Word → Word} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime h) (hk : PolyTime k) :
    PolyTime (fun w => increments (f w) (g w) (h w) (k w)) :=
  across_poly incrementAt_poly (pair_poly (pair_poly hf hg) (pair_poly hh hk))
    (polyTime_comp (g:=indices) indices_poly hk)

theorem increments_spec (p : Word) (z : Rat) (a : Sample) (xs : List Sample) :
    increments p (ratWord z) (sample a) (samples xs) = Q.rationals (rates p.length z a xs) := by
  have ix : indices (samples xs) = encodeList ((List.range xs.length).map ones) := by
    rw [samples,indices_spec,List.length_map]
  rw [increments,across,ix,mapWith_spec,←samples_cons]
  simp only [List.map_map,Function.comp_def,incrementAt,firstWord_pair,secondWord_pair,
    drop_samples,list_rates]
  rfl

end Bridge.Emit
