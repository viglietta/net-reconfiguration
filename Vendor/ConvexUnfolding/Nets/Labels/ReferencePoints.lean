module

public import ConvexUnfolding.Nets.Labels.FacetOrders

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual body points and facets of one fixed reference output

Every statement uses the supplied output `o` and its reference equation.
Facet membership is obtained from the actual sorted body records. The keyed
store identifies the three original expressions, before either corner order.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionD.BinarySourceAssembly
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment

noncomputable section

theorem points_body (x : W) (o : Output) (hr : Con.reference Ext.coeffHeight x = some o) :
    points (data x) = (List.range (Con.vertexCount o)).map
      (Con.physicalPoint o (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k)) := by
  change points (Con.physicalBody Ext.coeffHeight x).data = _
  rw [Val.points_data, Con.physicalBody_of_reference Ext.coeffHeight x o hr]
  rfl

theorem record_label_vertexCount (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output)
    (hr : Con.reference Ext.coeffHeight x = some o) (mask : W)
    (hroute : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length) (k : Fin 3) :
    recordLabel x mask i k < Con.vertexCount o := by
  have h := record_label_lt x src hx mask hroute i hi k
  rw [points_body x o hr, List.length_map, List.length_range] at h
  exact h

theorem record_corner_physical (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output)
    (hr : Con.reference Ext.coeffHeight x = some o) (mask : W)
    (hroute : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length) (k : Fin 3) :
    spatialCorner (DeterministicTreeChecker.face (recordInput x mask) i) k =
      Con.physicalPoint o (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k) (recordLabel x mask i k) := by
  rw [record_corner x src hx mask hroute i hi k, points_body x o hr]
  exact Val.pointAt_map_range _ _ _ (record_label_vertexCount x src hx o hr mask hroute i hi k)

/-- Each original labelled facet corner is its exact keyed vertex expression. -/
theorem facet_vertex_expr (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output)
    (hr : Con.reference Ext.coeffHeight x = some o)
    (q : HistoryPlan.Labels) (f : LiteralStellarBirth.EFacet)
    (hq : (q,f) ∈ (Con.facetLabels o).zip o.facets) (k : Fin 3) :
    labelAt q k < Con.vertexCount o ∧ Con.vertexE3 o (labelAt q k) = exprAt f k := by
  obtain ⟨p,hp,_,_,_,_,_,hread,_,_,_,_,hdom,_,_⟩ := Con.construct_spec x src hx
    (SectionB.FiniteSchedule.compressionBits (Ext.coeffHeight x))
    (1 / DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (Ext.coeffHeight x)))
  have he := Con.output_unique _ _ _ o p hr hp
  subst he
  have hrf := (Con.readFaces_zip _ _ _ hread).2 _ hq
  obtain ⟨h0,h1,h2,_⟩ := (DictionaryAlgebra.readFacet_some _ _ _).mp hrf
  have one : ∀ v e, (Con.pointStore o (SectionB.FiniteSchedule.compressionBits (Ext.coeffHeight x))).points v = some e →
      v < Con.vertexCount o ∧ Con.vertexE3 o v = e := by
    intro v e hv
    have hlt : v < Con.vertexCount o := by
      apply Classical.byContradiction
      intro hn
      rw [(hdom v).mpr hn] at hv
      cases hv
    exact ⟨hlt, Con.vertexE3_of_store o _ hread v e hv hlt⟩
  rcases fin3_cases k with rfl | rfl | rfl
  · exact one _ _ h0
  · exact one _ _ h1
  · exact one _ _ h2

/-- Mesh face labels and area are the same pair in the encoded physical body. -/
theorem body_face_record (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (j : Nat) (hj : j < (mesh x).faces.length) :
    ∃ r, r ∈ (Con.physicalBody Ext.coeffHeight x).faces ∧
      (faceLabels (data x)).getD j ⟨0,0,0⟩ = r.1 ∧ (faceAt (mesh x) j).area = r.2 := by
  obtain ⟨_, hfaces, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition
    (data x) (mesh x) (mesh_from_data x src hx)
  have hjf : j < (data x).faces.length := by
    rw [hfaces, List.length_map] at hj
    exact hj
  have hjb : j < (Con.physicalBody Ext.coeffHeight x).faces.length := by
    simpa only [data, Con.bodyData, PhysicalBody.data, List.length_map] using hjf
  refine ⟨(Con.physicalBody Ext.coeffHeight x).faces[j], List.getElem_mem hjb, ?_, ?_⟩
  · change (faceLabels (Con.physicalBody Ext.coeffHeight x).data).getD j _ = _
    rw [Val.faceLabels_data, ← List.getElem_eq_getD (h := by simpa using hjb), List.getElem_map]
  · have he : mesh x = (⟨(data x).faces.map (spatialFace (points (data x))), (mesh x).edges⟩ : Mesh) :=
      congrArg (fun fs => (⟨fs, (mesh x).edges⟩ : Mesh)) hfaces
    rw [he, MeshValidationComplete.mapped_faceAt (data x) _ j hjf]
    have hjf' : j < ((Con.physicalBody Ext.coeffHeight x).faces.map
        (fun p => (⟨p.1.a,p.1.b,p.1.c,ratCode p.2⟩ : FaceCode))).length := by
      simpa only [List.length_map] using hjb
    change (((Con.physicalBody Ext.coeffHeight x).faces.map
      (fun p => (⟨p.1.a,p.1.b,p.1.c,ratCode p.2⟩ : FaceCode)))[j]'hjf').area.value = _
    rw [List.getElem_map]
    exact Val.ratCode_value _

/-- Every mesh face is the sorted record of an actual member of this same output. -/
theorem body_face_facet (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output)
    (hr : Con.reference Ext.coeffHeight x = some o)
    (j : Nat) (hj : j < (mesh x).faces.length) :
    ∃ q f, (q,f) ∈ (Con.facetLabels o).zip o.facets ∧ f ∈ o.facets ∧
      (faceLabels (data x)).getD j ⟨0,0,0⟩ = Con.sortLabel q ∧
      (faceAt (mesh x) j).area = 2 * PointwiseEvaluation.value
        (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea f) := by
  obtain ⟨r, hrm, hlabel, harea⟩ := body_face_record x src hx j hj
  obtain ⟨_, _, _, _, _, hperm, _, _, _, _⟩ := Con.physicalBody_spec Ext.coeffHeight x src hx o hr
  have hm : r ∈ Con.records o (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k) := hperm.mem_iff.mp hrm
  obtain ⟨q, f, hq, hf, he⟩ := Con.mem_records o _ r hm
  refine ⟨q, f, hq, hf, hlabel.trans (congrArg Prod.fst he), ?_⟩
  exact harea.trans (congrArg Prod.snd he)

end
end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.record_corner_physical
#print axioms ConvexUnfolding.SectionJ.Labels.facet_vertex_expr
#print axioms ConvexUnfolding.SectionJ.Labels.body_face_facet
