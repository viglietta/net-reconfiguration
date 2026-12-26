import WireRead
import Blooming.EmitPlaneIntersections

namespace NetSpace.Triangle.Wire
open Bridge Complexity ConvexUnfolding
open BinaryTarget (points faceLabels pointAt FacetLabel normal signs)
open RationalArea (Q3 dot3)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open SectionI.Reg (rep natBits natBits_value unaryClampW_polyTime unaryClampW_spec)
open SectionG.EdgeIntegration
open Bloom.Search.Binary.Gen
open Bloom.Plan.EmitPlane (Q number_time)

variable {A : Type} {w : A → Word} {x : A → Input}

open SectionG.EdgeRecords (edgeWordOf ctr_length)
open SectionG.EdgeLabelSort (edgeVal)
open Bloom.Plan.EmitPlane (Vector)
open Bloom.Search.Binary (triple)
open Bloom

theorem vector {p : A → Q3} (h : Fast w (fun a => Emit.pointWord (p a))) :
    Bloom.Plan.EmitPlane.Vector w (fun a => Input.point (p a)) :=
  ⟨Mesh.front h, Mesh.front (Mesh.back h), Mesh.back (Mesh.back h)⟩

theorem tuple_eq (p : Q3) : triple (Input.tuple p) = Target.point (Input.point p) := by
  simp only [triple,List.finRange_succ,List.finRange_zero,List.flatMap_cons,List.flatMap_nil,
    List.map_nil,List.map_cons,List.append_nil,List.append_assoc,Target.point]
  rfl

theorem tuples {p : A → Q3} (h : Fast w (fun a => Emit.pointWord (p a))) :
    Fast w (fun a => triple (Input.tuple (p a))) :=
  (vector h).print.change fun _ => (tuple_eq _).symm

theorem printVertices (h : Fast w (fun a => (x a).word)) :
    Fast w (fun a => (x a).form.vertices.flatMap Target.point) := by
  obtain ⟨r,hr,e⟩ := (vector (p:=id) (Fast.self Emit.pointWord)).print
  have p := Emit.concat_poly (polyTime_comp (g:=r) hr secondWord_polyTime)
    (GateInit.const_poly []) polyTime_id
  apply ((vertices h).call p).change
  intro a
  rw [Emit.concat_spec _ _ _ _ ((points (x a).data).map Emit.pointWord) rfl]
  simp only [Input.form,List.flatMap_map,secondWord_pair,e,id]

variable {i : ∀ a, Fin (x a).mesh.edges.length}
variable (h : Fast w (fun a => (x a).word)) (k : Len w (fun a => (i a).val))
include h k

theorem edge :
    Fast w (fun a => edgeWordOf ((x a).mesh.edges[(i a).val])) := by
  have t : Fast w (fun a => encodeList ((x a).mesh.edges.map edgeWordOf)) := by
    apply (((readBits h).call edgeWordsOfBits_polyTime).call secondWord_polyTime).change
    intro a
    rw [edges_of_parseMesh _ _ (x a).parsed_mesh,secondWord_pair]
  exact nth t k (fun a => by
    simp only [List.getElem?_map,List.getElem?_eq_getElem (i a).isLt, Option.map_some])

theorem incident :
    Len w (fun a => (x a).mesh.edges[(i a).val].face0) ∧
    Len w (fun a => (x a).mesh.edges[(i a).val].face1) := by
  have u := edge h k
  exact ⟨(Mesh.front u).len.change fun a => by simp only [ctr_length],
    (Mesh.front (Mesh.back u)).len.change fun a => by simp only [ctr_length]⟩

omit h k in
private theorem read_label (u : Word) (j : Nat) (ls : List BinaryTarget.EdgeLabel)
    (p : ∃ ws, u = encodeList ws ∧ ws.map edgeVal = ls) (b : j < ls.length) :
    edgeVal (SectionF.RegisteredListFold.nthWord (pairWords u (rep j))) = ls.getD j (0,0) := by
  obtain ⟨ws,rfl,rfl⟩ := p
  have lt : j < ws.length := by simpa using b
  simp only [nthWord_spec,rep,List.length_replicate,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some]

omit h k in
private theorem read_ends {code : A → Word} (hp : Fast w code) (len : Len w (fun a => (points (x a).data).length))
    (v : ∀ a, edgeVal (code a) = (x a).label (i a)) :
    Len w (fun a => ((x a).label (i a)).1) ∧
    Len w (fun a => ((x a).label (i a)).2) := by
  have hb (a : A) := (x a).label_bounds (i a)
  exact ⟨valueLen (j:=fun a => ((x a).label (i a)).1) (hp.call firstWord_polyTime) len
      (fun a => congrArg Prod.fst (v a)) (fun a => (hb a).1.trans (hb a).2),
    valueLen (j:=fun a => ((x a).label (i a)).2) (hp.call secondWord_polyTime) len
      (fun a => congrArg Prod.snd (v a)) (fun a => (hb a).2)⟩

theorem ends :
    Len w (fun a => ((x a).label (i a)).1) ∧
    Len w (fun a => ((x a).label (i a)).2) := by
  refine read_ends (x:=x) (i:=i)
    ((((readBits h).call Emit.edgeWords_poly).pair k).call nthWord_polyTime) (countV h) ?_
  intro a
  exact read_label _ (i a).val (x a).labels (Emit.edgeWords_spec (x a).parsed)
    (by rw [Input.labels_length]; exact (i a).isLt)

theorem row : Fast w (fun a => (x a).form.row (i a)) := by
  obtain ⟨l,r⟩ := incident h k
  obtain ⟨u,v⟩ := ends h k
  have pin : Fast w (fun a => Emit.pointWord
      (pointAt (points (x a).data) ((x a).label (i a)).1)) := by
    apply (((vertices h).pair u).call nthWord_polyTime).change
    intro a
    have b := (x a).label_bounds (i a)
    exact Emit.Facet.lookup_spec _ _ (b.1.trans b.2)
  exact l.pair (r.pair (u.pair (v.pair (tuples pin))))

omit h k in
theorem rows : Fast Input.word (fun a => a.form.rows) := by
  let z := fun a : Input => a.mesh.edges.length
  have t : Fast (more Input.word z) (fun a => a.1.form.row a.2) :=
    row (x:=fun a : Mark z => a.1) (i:=fun a => a.2) (outer Input.word z) (idx Input.word z)
  exact loop (a:=z) (u:=fun a => pairWords (a.1.form.row a.2) []) (countE (x:=id) (Fast.self Input.word)) (t.pair (Fast.const []))

end NetSpace.Triangle.Wire
