import Bridge.EmitGrid
import Bridge.EmitRatSum

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

def weightedTerm (v : Word) := Q.mul (firstWord (secondWord v)) (secondWord (secondWord v))

theorem weightedTerm_poly : PolyTime weightedTerm :=
  Q.mul_poly (polyTime_comp firstWord_polyTime secondWord_polyTime)
    (polyTime_comp secondWord_polyTime secondWord_polyTime)

def moment (w : Word) := Q.sum (across weightedTerm (fun _ => []) (fun x => x) w)

theorem moment_poly : PolyTime moment :=
  polyTime_comp (g:=Q.sum) Q.sum_poly (across_poly weightedTerm_poly (const_poly []) polyTime_id)

theorem moment_spec (xs : List Sample) : moment (samples xs) = ratWord (Chain.moment xs) := by
  have h := Q.sum_spec (xs.map fun x => x.1*x.2)
  simp only [moment,samples,across,mapWith_spec,List.map_map,Function.comp_def,weightedTerm,sample,
    firstWord_pair,secondWord_pair,Q.mul_spec,Chain.moment,Q.rationals] at h ⊢
  exact h

def curve (p w : Word) := Q.round (Q.div (moment w) (ratWord 2)) p

theorem curve_poly {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => curve (f w) (g w)) :=
  Q.round_poly (Q.div_poly (polyTime_comp (g:=moment) moment_poly hg) (const_poly _)) hf

theorem curve_spec (p : Word) (xs : List Sample) :
    curve p (samples xs) = ratWord (Chain.c p.length xs) := by
  rw [curve,moment_spec,Q.div_spec,Q.round_spec]
  rfl

theorem drop_samples (xs : List Sample) (i : Nat) :
    dropWord (pairWords (samples xs) (ones i)) = samples (xs.drop i) := by
  rw [samples,dropWord_spec,ones_length,samples,List.map_drop]

theorem samples_cons (a : Sample) (xs : List Sample) :
    samples (a::xs) = pairWords (sample a) (samples xs) := rfl

end Bridge.Emit
