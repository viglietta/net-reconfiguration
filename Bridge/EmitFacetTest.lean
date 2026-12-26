import Bridge.EmitFacetScan
import Bridge.EmitTip
import Bridge.EmitRoot
import ConvexUnfolding.Nets.Validation.Areas

namespace Bridge.Emit.Facet
open Complexity ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open BinaryTarget (FacetLabel candidates)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (encodeList_append)
open RationalArea (Q3)
open SectionF.RegisteredListFold (nthWord nthWord_polyTime nthWord_spec)
open SectionF.SupportingPlaneProgram (PointList RepresentsPoint normalW normalW_polyTime
  normalW_represents vdot vdot_polyTime vdot_represents supportingWord supportingWord_spec
  supportingWord_polyTime)
open SectionI.Reg (ratWord ratWord_represents lenW lenW_polyTime lenW_value)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionI.Val (tri)

def lookup (xs i : Word) := nthWord (pairWords xs i)
def pack (v : Word) :=
  let xs := firstWord v
  let f := secondWord v
  let a := lookup xs (firstWord f)
  let b := lookup xs (firstWord (secondWord f))
  let c := lookup xs (secondWord (secondWord f))
  pairWords (pairWords a (pairWords b c)) xs

theorem lookup_poly {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => lookup (f w) (g w)) :=
  polyTime_comp (g:=nthWord) nthWord_polyTime (pair_poly hf hg)

theorem pack_poly : PolyTime pack := by
  have s := polyTime_comp secondWord_polyTime secondWord_polyTime
  have x := firstWord_polyTime
  exact pair_poly (pair_poly (lookup_poly x (polyTime_comp firstWord_polyTime secondWord_polyTime))
    (pair_poly (lookup_poly x (polyTime_comp firstWord_polyTime s))
      (lookup_poly x (polyTime_comp secondWord_polyTime s)))) x

theorem lookup_spec (xs : List Q3) (i : Nat) (hi : i < xs.length) :
    lookup (points xs) (ones i) = pointWord (BinaryTarget.pointAt xs i) := by
  rw [lookup,points,nthWord_spec,ones_length]
  simp [BinaryTarget.pointAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem pack_spec (xs : List Q3) (f : FacetLabel) (hf : f ∈ candidates xs.length) :
    pack (pairWords (points xs) (code f)) =
      pairWords (pairWords (pointWord (BinaryTarget.pointAt xs f.a))
        (pairWords (pointWord (BinaryTarget.pointAt xs f.b))
          (pointWord (BinaryTarget.pointAt xs f.c)))) (points xs) := by
  obtain ⟨_,_,c⟩ := (BinaryTarget.mem_candidates _ _).mp hf
  simp only [pack,code,firstWord_pair,secondWord_pair,lookup_spec xs f.a (by omega),
    lookup_spec xs f.b (by omega),lookup_spec xs f.c c]

theorem point_list (xs : List Q3) : PointList (xs.map pointWord) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (represents x) ih

def supports (v : Word) := supportingWord (pack v)

theorem supports_poly : PolyTime supports := polyTime_comp (g:=supportingWord) supportingWord_polyTime pack_poly

theorem supports_spec (xs : List Q3) (f : FacetLabel) (hf : f ∈ candidates xs.length) :
    supports (pairWords (points xs) (code f)) = [BinaryTarget.supporting xs f] := by
  rw [supports,pack_spec _ _ hf]
  exact supportingWord_spec _ _ _ _ _ _ (represents _) (represents _) (represents _) _ _ (point_list xs)

def area (v : Word) := Q.exactRoot (normW (vdot normalW normalW (pack v)))

theorem area_poly : PolyTime area :=
  polyTime_comp (g:=Q.exactRoot) Q.exactRoot_poly (polyTime_comp (g:=normW) normW_polyTime
    (polyTime_comp (g:=vdot normalW normalW)
      (vdot_polyTime _ _ normalW_polyTime normalW_polyTime) pack_poly))

theorem area_spec (xs : List Q3) (f : FacetLabel) (hf : f ∈ candidates xs.length)
    (a : Rat) (pos : 0 < a)
    (sq : a*a = tri (BinaryTarget.pointAt xs f.a) (BinaryTarget.pointAt xs f.b)
        (BinaryTarget.pointAt xs f.c)) :
    area (pairWords (points xs) (code f)) = ratWord a := by
  have normal := normalW_represents _ _ _ (points xs) _ _ _
    (represents (BinaryTarget.pointAt xs f.a)) (represents (BinaryTarget.pointAt xs f.b))
    (represents (BinaryTarget.pointAt xs f.c))
  have e := normW_ratWord (vdot_represents (f:=normalW) (g:=normalW) normal normal)
  rw [area,pack_spec _ _ hf,e]
  exact (congrArg (fun u => Q.exactRoot (ratWord u)) sq.symm).trans
    (Q.exactRoot_spec _ (Rat.le_of_lt pos))

end Bridge.Emit.Facet
