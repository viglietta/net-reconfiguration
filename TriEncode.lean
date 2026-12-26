import TriArea
import Bridge.EmitEndpoint
import ConvexUnfolding.Machines.Verifier.EdgeIntegration

namespace Bridge.Tri

open Complexity SingleCut ConvexUnfolding GateInit
open TargetRuntime.BinaryArithmetic
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionF.SupportingPlaneProgram (PointList)
open SectionG.HullPipeline SectionG.EdgeIntegration
open SectionI.Reg (natBits mapWith_spec)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open BinaryTarget (Data FacetLabel parse meshFromData points faceLabels)

def label (f : FacetLabel) : Word :=
  pairWords (natBits f.a) (pairWords (natBits f.b) (natBits f.c))

def word (d : Data) {m : Nat} (a b : Masks.Mask m) : Word :=
  pairWords (pairWords (Emit.points (points d)) (encodeList ((faceLabels d).map label)))
    (pairWords (hinges a) (hinges b))

private def triple (g : Word → Word) (w : Word) : Word :=
  pairWords (g (firstWord w)) (pairWords (g (firstWord (secondWord w))) (g (secondWord (secondWord w))))

private theorem triple_poly {g : Word → Word} (hg : PolyTime g) : PolyTime (triple g) :=
  pair_poly (polyTime_comp (g:=g) hg firstWord_polyTime)
    (pair_poly (polyTime_comp (g:=g) hg (polyTime_comp firstWord_polyTime secondWord_polyTime))
      (polyTime_comp (g:=g) hg (polyTime_comp secondWord_polyTime secondWord_polyTime)))

private def table (g f : Word → Word) :=
  Emit.across (fun w => triple g (secondWord w)) (fun _ => []) f

private theorem table_poly {g f : Word → Word} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime (table g f) :=
  Emit.across_poly (polyTime_comp (g:=triple g) (triple_poly hg) secondWord_polyTime)
    (const_poly []) hf

private theorem table_eq (g f : Word → Word) {bits : Word} {ws : List Word}
    (h : f bits = encodeList ws) :
    table g f bits = encodeList (ws.map (triple g)) := by
  simp only [table, Emit.across, h, mapWith_spec, secondWord_pair]

private theorem point_norm {ws : List Word} {xs : List RationalArea.Q3} (h : PointList ws xs) :
    ws.map (triple normW) = xs.map Emit.pointWord := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    simp only [List.map_cons, triple, Emit.pointWord, normW_ratWord hp.1,
      normW_ratWord hp.2.1, normW_ratWord hp.2.2, ih]

private def vertices := table normW (fun w => firstWord (listsOf w))
private def labels := table trim triplesFromBits

private theorem vertices_eq {bits : Word} {d : Data} (h : parse bits = some d) :
    vertices bits = Emit.points (points d) := by
  obtain ⟨ws,rs,he,hv,_⟩ := SectionG.HullStreams.streamWord_some bits d h
  have eq : firstWord (listsOf bits) = encodeList ws := by
    simp only [listsOf, he, firstWord_pair, secondWord_pair]
  rw [vertices,table_eq normW (fun w => firstWord (listsOf w)) (bits:=bits) eq,point_norm hv]
  rfl

private theorem labels_eq {bits : Word} {d : Data} (h : parse bits = some d) :
    labels bits = encodeList ((faceLabels d).map label) := by
  obtain ⟨ws,he,hl⟩ := triplesFromBits_parsed bits d h
  rw [labels,table_eq _ _ he,← hl,List.map_map]
  apply congrArg encodeList
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply, triple, label, tripleVal, SectionI.Reg2.trim_natBits _ _ rfl]

def erase (w : Word) : Word :=
  let bits := firstWord w
  let m := (edgeCtrW bits).length
  pairWords (pairWords (vertices bits) (labels bits))
    (pairWords ((firstWord (secondWord w)).take m) ((secondWord (secondWord w)).take m))

def restore (w : Word) : Word :=
  let bits := Emit.Facet.mesh (firstWord (firstWord w))
  Binary.encode bits (Emit.padded bits (firstWord (secondWord w)))
    (Emit.padded bits (secondWord (secondWord w)))

theorem erase_poly : PolyTime erase := by
  have hv : PolyTime vertices := table_poly normW_polyTime
    (polyTime_comp firstWord_polyTime listsOf_polyTime)
  have hl : PolyTime labels := table_poly trim_polyTime triplesFromBits_polyTime
  have hc := polyTime_comp (g:=edgeCtrW) edgeCtrW_polyTime firstWord_polyTime
  exact pair_poly (pair_poly (polyTime_comp (g:=vertices) hv firstWord_polyTime)
    (polyTime_comp (g:=labels) hl firstWord_polyTime))
    (pair_poly (take_poly (polyTime_comp firstWord_polyTime secondWord_polyTime) hc)
      (take_poly (polyTime_comp secondWord_polyTime secondWord_polyTime) hc))

theorem restore_poly : PolyTime restore := by
  have hm := polyTime_comp (g:=Emit.Facet.mesh) Emit.Facet.mesh_poly
    (polyTime_comp firstWord_polyTime firstWord_polyTime)
  exact pair_poly hm
    (pair_poly (Emit.padded_poly hm (polyTime_comp firstWord_polyTime secondWord_polyTime))
      (Emit.padded_poly hm (polyTime_comp secondWord_polyTime secondWord_polyTime)))

variable {mesh : Word} {d : Data} {M : MaskAdapter.Mesh} {m : Nat}

private theorem parsed (h : parse mesh = some d) (hm : meshFromData d = some M) :
    BinaryTarget.parseMesh mesh = some M := by
  simp [BinaryTarget.parseMesh,h,hm]

private theorem unpad (hle : m ≤ Wire.Width mesh) (a : Masks.Mask m) :
    (Binary.endpoint mesh a).take m = hinges a := by
  rw [Binary.endpoint,Wire.packed hle,CountingBridge.padMask]
  conv => lhs; arg 1; rw [← hingeCount a]
  exact List.take_left

theorem erase_ok (h : parse mesh = some d) (hm : meshFromData d = some M)
    (size : m = M.edges.length) (a b : Masks.Mask m) :
    erase (Binary.instanceWord mesh a b) = word d a b := by
  have hp := parsed h hm
  have hle : m ≤ Wire.Width mesh := size.symm ▸ BinaryTarget.parseMesh_edge_bound _ _ hp
  have cnt := (hedge_discharged mesh M hp).trans size.symm
  simp only [erase,Binary.instanceWord,Binary.encode,firstWord_pair,secondWord_pair,cnt,
    vertices_eq h,labels_eq h,unpad hle,word]

theorem restore_ok (h : parse mesh = some d) (hm : meshFromData d = some M)
    (size : m = M.edges.length) (a b : Masks.Mask m) :
    restore (word d a b) = Binary.instanceWord mesh a b := by
  have hle : m ≤ Wire.Width mesh := size.symm ▸ BinaryTarget.parseMesh_edge_bound _ _ (parsed h hm)
  simp only [restore,word,firstWord_pair,secondWord_pair,recover h hm,
    Emit.padded_spec mesh a hle,Emit.padded_spec mesh b hle,Binary.instanceWord]

end Bridge.Tri
