import Bridge.EmitTip

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

open Chain.Patch (mark window source point)
open Padded (Point)

def chunk (p q u v flags : Word) :=
  let x := firstWord v
  let z := firstWord (secondWord v)
  pairWords (pairWords (ratWord (1/2)) z)
    (if flags.headD false then pairWords (tip x z (rise p q u x z)) [] else [])

theorem chunk_poly {f g h j k : Word → Word} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime h) (hj : PolyTime j) (hk : PolyTime k) :
    PolyTime (fun w => chunk (f w) (g w) (h w) (j w) (k w)) := by
  have x := polyTime_comp firstWord_polyTime hj
  have z := polyTime_comp firstWord_polyTime (polyTime_comp secondWord_polyTime hj)
  exact pair_poly (pair_poly (const_poly _) z) (cond_poly hk
    (pair_poly (tip_poly x z (rise_poly hf hg hh x z)) (const_poly [])) (const_poly []))

variable {ι : Type} (d : Problem ι) (p q : Word) {b : Nat}
  (fine : Chain.Precision d p.length q.length b)
include fine

private theorem chunk_plain (v : Point d) (hv : v ∈ Chain.column d) (fs : Word) :
    chunk p q (ratWord (Chain.unit d)) (samples (window d p.length q.length v)) (false::fs) =
      points [point d p.length q.length v] := by
  obtain ⟨a,x,cs,e,_⟩ := Chain.Patch.read d fine v hv
  rw [Chain.Patch.on_column d v hv,source,e,samples_cons,samples_cons]
  simp only [chunk,secondWord_pair,firstWord_pair,List.headD_cons,Bool.false_eq_true,ite_false]
  rfl

private theorem chunk_split (l : ι × Bool) (fs : Word) :
    chunk p q (ratWord (Chain.unit d)) (samples (window d p.length q.length (.Q l))) (true::fs) =
      points [point d p.length q.length (.Q l), point d p.length q.length (.Y l)] := by
  obtain ⟨a,x,z,t,cs,ex,ez,hx,hz,_⟩ := Chain.Patch.group d fine l
  rw [ez,samples_cons,samples_cons]
  simp only [chunk,secondWord_pair,firstWord_pair,List.headD_cons,ite_true]
  rw [rise_spec,tip_spec,hx,hz]
  simp only [point,source,ex,ez,Chain.Patch.rise]
  rfl

theorem chunk_spec (v : Point d) (hv : v ∈ Chain.column d) (fs : Word) :
    chunk p q (ratWord (Chain.unit d)) (samples (window d p.length q.length v)) (mark d v::fs) =
      points ((Chain.Patch.emit d v).map (point d p.length q.length)) := by
  cases v with
  | Q l => exact chunk_split d p q fine l fs
  | _ => exact chunk_plain d p q fine _ hv fs

end Bridge.Emit
