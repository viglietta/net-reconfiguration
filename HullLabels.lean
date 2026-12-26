import HullSpec

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

abbrev verts := points x.data
abbrev facets := faceLabels x.data

theorem scan : hullFacets x.verts = some x.facets :=
  (meshFromData_decomposition _ _ x.good).1

theorem verts_ok : 4 ≤ x.verts.length ∧ x.verts.Nodup :=
  (hullFacets_input_checks _ _ x.scan).1

theorem facet_mem (f : x.Face) : x.facet f ∈ x.facets :=
  List.mem_of_getElem? (x.facet_at f)

theorem triangle_eq (f : x.Face) : x.triangle f = labelTriangle x.verts (x.facet f) := by
  have h := (meshFromData_decomposition _ _ x.good).2.1
  have size : f.val < x.data.faces.length := by
    have e := x.face_count
    rw [h,List.length_map] at e
    rw [← e]; exact f.isLt
  change (MaskAdapter.faceAt ⟨x.mesh.faces,x.mesh.edges⟩ f.val).triangle = _
  rw [h,MeshValidationComplete.mapped_face_triangle _ _ _ size]
  rfl

theorem facet_index (f : x.Face) : f.val < x.facets.length := by
  rw [show x.facets.length = x.n+1 from x.facets_length]; exact f.isLt

theorem facet_injective : Function.Injective x.facet := by
  intro f g eq
  exact Fin.ext ((List.Nodup.getD_inj (x.facet_index f) (x.facet_index g)
    (hullFacets_nodup _ _ x.scan)).mp eq)

theorem facet_valid (f : x.Face) :
    (x.facet f).a < (x.facet f).b ∧ (x.facet f).b < (x.facet f).c ∧
    (x.facet f).c < x.verts.length :=
  (mem_candidates _ _).mp (((hullFacets_membership _ _ x.scan _).mp (x.facet_mem f)).1)

def atCorner (f : x.Face) (i : Nat) :=
  i = (x.facet f).a ∨ i = (x.facet f).b ∨ i = (x.facet f).c

theorem corner_index {f : x.Face} {i : Nat} (h : x.atCorner f i) : i < x.verts.length := by
  have e := x.facet_valid f
  unfold atCorner at h
  omega

theorem covered {i : Nat} (h : i < x.verts.length) : ∃ f, x.atCorner f i := by
  obtain ⟨t,m,a⟩ := hullFacets_vertex_index_covered _ _ x.scan i h
  obtain ⟨j,hj,hf⟩ := List.getElem_of_mem m
  have size : j < x.n+1 := x.facets_length ▸ hj
  refine ⟨⟨j,size⟩,?_⟩
  have e : x.facet ⟨j,size⟩ = t := (List.getElem_eq_getD (h:=hj) ⟨0,0,0⟩).symm.trans hf
  rw [atCorner,e]
  simpa [containsVertex] using a

theorem missing {f g : x.Face} (ne : g ≠ f) :
    ¬(x.atCorner g (x.facet f).a ∧ x.atCorner g (x.facet f).b ∧ x.atCorner g (x.facet f).c) := by
  intro h
  apply ne
  apply x.facet_injective
  have v := x.facet_valid f
  have w := x.facet_valid g
  unfold atCorner at h
  have a : (x.facet g).a = (x.facet f).a := by omega
  have b : (x.facet g).b = (x.facet f).b := by omega
  have c : (x.facet g).c = (x.facet f).c := by omega
  generalize x.facet g = G at *
  generalize x.facet f = F at *
  cases G; cases F; simp_all

theorem incident_iff (f : x.Face) (i : Fin x.mesh.edges.length) :
    (f = x.form.left i ∨ f = x.form.right i) ↔
      x.atCorner f (x.label i).1 ∧ x.atCorner f (x.label i).2 := by
  have h := mem_incident_iff x.facets (x.label i) f.val
  rw [x.exact_incidence] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,x.facet_index,true_and,
    containsVertex,decide_eq_true_eq] at h
  simpa only [Fin.ext_iff,form,atCorner,facet] using h

theorem lr_ne (i : Fin x.mesh.edges.length) : x.form.left i ≠ x.form.right i :=
  fun e => (x.edge_ok i).2.2.1 (congrArg Fin.val e)

theorem pair_index {f : x.Face} {p q : Nat} (hp : x.atCorner f p)
    (hq : x.atCorner f q) (lt : p < q) : ∃ i, x.label i = (p,q) := by
  have t : (p,q) ∈ x.labels := by
    refine (mem_edgeLabels_iff _ _).mpr ⟨x.facet f,x.facet_mem f,?_⟩
    have h := x.facet_valid f
    unfold atCorner at hp hq
    simp only [Prod.mk.injEq]
    omega
  obtain ⟨j,hj,h⟩ := List.getElem_of_mem t
  have k : j < x.mesh.edges.length := x.labels_length ▸ hj
  exact ⟨⟨j,k⟩,(List.getElem_eq_getD (h:=hj) (0,0)).symm.trans h⟩

theorem neighbor {f : x.Face} {p q : Nat} (hp : x.atCorner f p)
    (hq : x.atCorner f q) (lt : p < q) : ∃ g, g ≠ f ∧ x.atCorner g p ∧ x.atCorner g q := by
  obtain ⟨i,hi⟩ := x.pair_index hp hq lt
  have u (g : x.Face) := x.incident_iff g i
  simp only [hi] at u
  rcases (u f).mpr ⟨hp,hq⟩ with e|e
  · exact ⟨_,by rw [e]; exact (x.lr_ne i).symm,(u _).mp (.inr rfl)⟩
  · exact ⟨_,by rw [e]; exact x.lr_ne i,(u _).mp (.inl rfl)⟩

end
end NetSpace.Triangle.Input
