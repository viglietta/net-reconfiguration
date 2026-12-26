import WireData
import MeshRead
import Blooming.EmitPlaneField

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


theorem readBits (h : Fast w (fun a => (x a).word)) : Fast w (fun a => (x a).bits) := by
  apply ((h.call Tri.restore_poly).call firstWord_polyTime).change
  intro a
  simp only [Input.restore,Input.fullWord,Binary.instanceWord,Binary.encode,firstWord_pair]

theorem vertices (h : Fast w (fun a => (x a).word)) :
    Fast w (fun a => Emit.points (points (x a).data)) :=
  Mesh.front (Mesh.front h)

theorem labels (h : Fast w (fun a => (x a).word)) :
    Fast w (fun a => encodeList ((faceLabels (x a).data).map Tri.label)) :=
  Mesh.back (Mesh.front h)

theorem count {p : A → List Word} (h : Fast w (fun a => encodeList (p a))) :
    Len w (fun a => (p a).length) := by
  apply Fast.change (h.call SectionG.RouteTraversal.countW_polyTime).len
  intro a
  simp only [SectionG.RouteTraversal.countW_spec,SectionG.EdgeRecords.ctr_length]

theorem countV (h : Fast w (fun a => (x a).word)) :
    Len w (fun a => (points (x a).data).length) := by
  refine (count (p := fun a => (points (x a).data).map Emit.pointWord) (vertices h)).change ?_
  intro a
  simp only [List.length_map]

theorem countF (h : Fast w (fun a => (x a).word)) :
    Len w (fun a => (x a).n + 1) := by
  refine (count (labels h)).change ?_
  intro a
  simp only [List.length_map,Input.facets_length]

theorem countN (h : Fast w (fun a => (x a).word)) :
    Len w (fun a => (x a).n) := by
  apply Fast.change (countF h).tail
  intro a
  simp [rep]

theorem countE (h : Fast w (fun a => (x a).word)) :
    Len w (fun a => (x a).mesh.edges.length) := by
  apply Fast.change ((readBits h).call edgeCtrW_polyTime).len
  intro a
  simp only [hedge_discharged _ _ (x a).parsed_mesh]

theorem nth {ys : A → List Word} {i : A → Nat} {u : A → Word}
    (h : Fast w (fun a => encodeList (ys a))) (k : Len w i)
    (e : ∀ a, (ys a)[i a]? = some (u a)) : Fast w u := by
  apply ((h.pair k).call nthWord_polyTime).change
  intro a
  simp only [nthWord_spec,rep,List.length_replicate,List.getD_eq_getElem?_getD,e,Option.getD_some]

theorem valueLen {p : A → Word} {n j : A → Nat} (h : Fast w p) (b : Len w n)
    (v : ∀ a, TargetRuntime.BinaryArithmetic.value (p a) = j a)
    (l : ∀ a, j a < n a) : Len w j := by
  apply Fast.change ((h.pair b).call unaryClampW_polyTime)
  intro a
  simp only [unaryClampW_spec,rep,List.length_replicate,v,min_eq_left (l a).le]

theorem facet_mem (a : Input) (f : Fin (a.n + 1)) :
    a.facet f ∈ BinaryTarget.candidates (points a.data).length := by
  have e := ((MeshValidationComplete.meshFromData_nonempty_iff a.data).mp ⟨a.mesh,a.good⟩).1
  have m := List.mem_of_getElem? (a.facet_at f)
  rw [← Emit.Facet.extracted _ _ e] at m
  exact (List.mem_filter.mp m).1

theorem facet (h : Fast w (fun a => (x a).word)) {f : ∀ a, Fin ((x a).n + 1)}
    (k : Len w (fun a => (f a).val)) :
    Fast w (fun a => Emit.Facet.code ((x a).facet (f a))) := by
  have q : Fast w (fun a => Tri.label ((x a).facet (f a))) :=
    nth (labels h) k (fun a => by rw [List.getElem?_map,Input.facet_at]; rfl)
  have l (a : A) := (BinaryTarget.mem_candidates _ _).mp (facet_mem (x a) (f a))
  have len := countV h
  have p : Len w (fun a => ((x a).facet (f a)).a) :=
    valueLen (Mesh.front q) len (fun _ => natBits_value _) (fun a => by have := l a; omega)
  have r : Len w (fun a => ((x a).facet (f a)).b) :=
    valueLen (Mesh.front (Mesh.back q)) len (fun _ => natBits_value _) (fun a => by have := l a; omega)
  have s : Len w (fun a => ((x a).facet (f a)).c) :=
    valueLen (Mesh.back (Mesh.back q)) len (fun _ => natBits_value _) (fun a => (l a).2.2)
  exact p.pair (r.pair s)

end NetSpace.Triangle.Wire
