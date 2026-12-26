import Bridge.IntegralGrid
import Bridge.EmitBody

namespace Bridge.Integral
open Complexity ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (ratWord mapWith_spec)
open SectionI.Reg3 (encodeList_append)
open RationalArea Emit

def fields (z : Word) : Word :=
  let p := secondWord z
  pairWords (firstWord p) (pairWords (firstWord (secondWord p))
    (pairWords (secondWord (secondWord p)) []))

def flatten := concat fields (fun _ => []) (fun w => w)

def multiplier (w : Word) :=
  Q.mul (ratWord 2) (Q.cast (Q.common (flatten w)))

def multiply (z : Word) : Word :=
  let k := firstWord z
  let p := secondWord z
  pairWords (Q.mul k (firstWord p)) (pairWords (Q.mul k (firstWord (secondWord p)))
    (Q.mul k (secondWord (secondWord p))))

def convert := across multiply multiplier (fun w => w)
def body (w : Word) := Facet.mesh (convert w)

theorem fields_poly : PolyTime fields := by
  have p := secondWord_polyTime
  have tail := polyTime_comp secondWord_polyTime p
  exact pair_poly (polyTime_comp firstWord_polyTime p)
    (pair_poly (polyTime_comp firstWord_polyTime tail)
      (pair_poly (polyTime_comp secondWord_polyTime tail) (const_poly [])))

theorem flatten_poly : PolyTime flatten :=
  concat_poly fields_poly (const_poly []) polyTime_id

theorem multiplier_poly : PolyTime multiplier :=
  Q.mul_poly (const_poly _) (polyTime_comp (g:=Q.cast) Q.cast_poly
    (polyTime_comp (g:=Q.common) Q.common_poly flatten_poly))

theorem multiply_poly : PolyTime multiply := by
  have p := secondWord_polyTime
  have tail := polyTime_comp secondWord_polyTime p
  have k := firstWord_polyTime
  exact pair_poly (Q.mul_poly k (polyTime_comp firstWord_polyTime p))
    (pair_poly (Q.mul_poly k (polyTime_comp firstWord_polyTime tail))
      (Q.mul_poly k (polyTime_comp secondWord_polyTime tail)))

theorem convert_poly : PolyTime convert :=
  across_poly multiply_poly multiplier_poly polyTime_id

theorem body_poly : PolyTime body :=
  polyTime_comp (g:=Facet.mesh) Facet.mesh_poly convert_poly

theorem flatten_spec (v : List Q3) :
    flatten (points v) = Q.rationals (v.flatMap coords) := by
  rw [flatten,concat_spec _ _ _ _ (v.map pointWord) rfl,List.flatMap_map]
  induction v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih,Q.rationals,Q.rationals,List.map_append,encodeList_append]
    simp only [fields,pointWord,firstWord_pair,secondWord_pair]
    rfl

theorem multiplier_spec (v : List Q3) :
    multiplier (points v) = ratWord (factor v) := by
  rw [multiplier,flatten_spec,Q.cast_spec,Q.common_spec,Q.mul_spec]
  rfl

theorem convert_spec (v : List Q3) :
    convert (points v) = points (v.map (scale3 (factor v))) := by
  rw [convert,across,multiplier_spec,points,points,mapWith_spec,List.map_map,List.map_map]
  simp only [Function.comp_def,multiply,pointWord,firstWord_pair,secondWord_pair,Q.mul_spec,scale3]

theorem body_spec {flags : List Bool} {v : List Q3} {a : BinaryTarget.FacetLabel → Rat}
    (g : HullBody.Geometry flags v a) :
    body (points v) =
      HullBody.word flags (v.map (scale3 (factor v))) (fun f => factor v*factor v*a f) := by
  rw [body,convert_spec,Facet.hull_spec (Dilate.geometry (positive _) g)]

structure Transfer (old new : Word) : Prop where
  grid : IntegerMesh new
  scaled : ∃ d : Nat, 0 < d ∧ ∀ M, BinaryTarget.parseMesh old = some M →
    BinaryTarget.parseMesh new = some (Dilate.mesh d M)
  labels : ∀ D E, BinaryTarget.parse old = some D → BinaryTarget.parse new = some E →
    BinaryTarget.faceLabels D = BinaryTarget.faceLabels E
  eq : ∀ m r, @valid m r old = @valid m r new

theorem transfer {flags : List Bool} {v : List Q3} {a : BinaryTarget.FacetLabel → Rat}
    (g : HullBody.Geometry flags v a) :
    Transfer (Facet.mesh (points v)) (body (points v)) := by
  obtain ⟨M,p,_⟩ := g.accepted
  have q := Dilate.parse_scaled (positive v) g p
  have pos : 0 < (2*denominator v:Nat) := by
    apply Rat.natCast_pos.mp
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    exact positive v
  rw [Facet.hull_spec g,body_spec g]
  refine ⟨?_,⟨2*denominator v,pos,?_⟩,?_,Dilate.valid_eq (Rat.ne_of_gt (positive v)) p q⟩
  · rw [BinaryTarget.parseMesh,HullBody.parsed] at q
    exact ⟨_,_,HullBody.parsed ..,q,lattice g⟩
  · intro N hp
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    exact Dilate.parse_scaled (positive v) g hp
  · intro D E h k
    rw [HullBody.parsed] at h k
    cases Option.some.inj h
    cases Option.some.inj k
    rw [HullBody.labels,HullBody.labels]

end Bridge.Integral
