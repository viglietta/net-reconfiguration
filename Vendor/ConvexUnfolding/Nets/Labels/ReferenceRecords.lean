module

public import ConvexUnfolding.Nets.Labels.ReferencePoints

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Reference facets and corner orders for the actual checker tree

One supplied output `o` is used throughout. Each actual checker record is
identified with a member of `o.facets` and the composition of its label-sorting
order and traversal order. The expression identities hold before evaluation;
the reference and scheduled physical identities are their specializations.
Shared hinge labels give reference position and height gluing.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionD.BinarySourceAssembly
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionJ.TheoremT

noncomputable section

/-- The reference footprint of the actual record label. -/
def recordPoint (x : W) (o : Output) (mask : W) (i : Nat) (k : Fin 3) : TriangleSemantics.Point Rat :=
  let p := Con.refPoint o (recordLabel x mask i k)
  (p.x,p.y)

/-- The unsqueezed reference height of the actual record label. -/
def recordHeight (x : W) (o : Output) (mask : W) (i : Nat) (k : Fin 3) : Rat :=
  (Con.refPoint o (recordLabel x mask i k)).z

/-- One record comes from one original facet, with exact expression-corner order. -/
theorem record_facet (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : Output) (hr : Con.reference Ext.coeffHeight x = some o) (mask : W)
    (hroute : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length) :
    ∃ (f : LiteralStellarBirth.EFacet) (p : Order), f ∈ o.facets ∧
      (∀ k : Fin 3, Con.vertexE3 o (recordLabel x mask i k) = exprAt f (p.index k)) ∧
      DeterministicTreeChecker.area (recordInput x mask) i = 2 * PointwiseEvaluation.value
        (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea f) := by
  let v := visitAt (traversal (mesh x) mask) i
  obtain ⟨q, f, hq, hf, hlabel, harea⟩ := body_face_facet x src hx o hr
    v.source (record_source_lt x mask hroute i hi)
  obtain ⟨s, hs⟩ := sort_order q
  refine ⟨f, composeOrder s v.order, hf, ?_, ?_⟩
  · intro k
    change Con.vertexE3 o (Strong.BodyFacets.labAt
      ((BinaryTarget.faceLabels (data x)).getD v.source ⟨0,0,0⟩) (v.order.index k)) = _
    rw [hlabel, hs, composeOrder_index]
    exact (facet_vertex_expr x src hx o hr q f hq _).2
  · have hi' : i < (traversal (mesh x) mask).length := by
      simpa only [recordInput, records_length] using hi
    rw [recordInput, area_record _ _ _ hi']
    exact harea

/-- Select facets only after proving their membership and expression identities. -/
theorem record_facets (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : Output) (hr : Con.reference Ext.coeffHeight x = some o) (mask : W)
    (hroute : RouteValid (mesh x) mask (traversal (mesh x) mask)) :
    ∃ (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order),
      ∀ i, i < (recordInput x mask).length → fac i ∈ o.facets ∧
        (∀ k : Fin 3, Con.vertexE3 o (recordLabel x mask i k) = exprAt (fac i) ((ord i).index k)) ∧
        DeterministicTreeChecker.area (recordInput x mask) i = 2 * PointwiseEvaluation.value
          (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea (fac i)) := by
  obtain ⟨f0,p0,_⟩ := record_facet x src hx o hr mask hroute 0
    (record_input_valid x src hx mask hroute).1
  have hex : ∀ i, ∃ fp : LiteralStellarBirth.EFacet × Order,
      i < (recordInput x mask).length → fp.1 ∈ o.facets ∧
        (∀ k : Fin 3, Con.vertexE3 o (recordLabel x mask i k) = exprAt fp.1 (fp.2.index k)) ∧
        DeterministicTreeChecker.area (recordInput x mask) i = 2 * PointwiseEvaluation.value
          (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea fp.1) := by
    intro i
    by_cases hi : i < (recordInput x mask).length
    · obtain ⟨f,p,h⟩ := record_facet x src hx o hr mask hroute i hi
      exact ⟨(f,p), fun _ => h⟩
    · exact ⟨(f0,p0), fun h => False.elim (hi h)⟩
  let sel := fun i => Classical.choose (hex i)
  refine ⟨fun i => (sel i).1, fun i => (sel i).2, ?_⟩
  intro i hi
  exact Classical.choose_spec (hex i) hi

theorem record_facet_value (x mask : W) (o : Output) (i : Nat)
    (f : LiteralStellarBirth.EFacet) (p : Order)
    (he : ∀ k : Fin 3, Con.vertexE3 o (recordLabel x mask i k) = exprAt f (p.index k))
    (u : Rat) (k : Fin 3) :
    (Con.vertexE3 o (recordLabel x mask i k)).value u =
      spatialCorner (facetTriangle (permValue p (f.value u))) k := by
  rw [he k]
  exact exprAt_value p f u k

theorem record_facet_reference (x mask : W) (o : Output) (i : Nat)
    (f : LiteralStellarBirth.EFacet) (p : Order)
    (he : ∀ k : Fin 3, Con.vertexE3 o (recordLabel x mask i k) = exprAt f (p.index k))
    (k : Fin 3) : Con.refPoint o (recordLabel x mask i k) =
      spatialCorner (facetTriangle (permValue p (f.value 0))) k := by
  rw [Val.refPoint_value]
  exact record_facet_value x mask o i f p he 0 k

theorem spatialTriangle_eq_of_corners (a b : SpatialTriangle)
    (h : ∀ k : Fin 3, spatialCorner a k = spatialCorner b k) : a = b := by
  obtain ⟨a0,a1,a2⟩ := a
  obtain ⟨b0,b1,b2⟩ := b
  have h0 : a0 = b0 := h 0
  have h1 : a1 = b1 := h 1
  have h2 : a2 = b2 := h 2
  cases h0
  cases h1
  cases h2
  rfl

theorem record_facet_physical (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output)
    (hr : Con.reference Ext.coeffHeight x = some o) (mask : W)
    (hroute : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length)
    (f : LiteralStellarBirth.EFacet) (p : Order)
    (he : ∀ k : Fin 3, Con.vertexE3 o (recordLabel x mask i k) = exprAt f (p.index k)) :
    DeterministicTreeChecker.face (recordInput x mask) i =
      physicalFacetTriangle (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k)
        (permValue p (f.value (SectionI.TheoremT.tSched Ext.coeffHeight x))) := by
  apply spatialTriangle_eq_of_corners
  intro k
  rw [record_corner_physical x src hx o hr mask hroute i hi k, physical_facet_corner]
  exact congrArg (SectionB.RationalCircuitIdentities.physicalPoint
    (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k))
      (record_facet_value x mask o i f p he (SectionI.TheoremT.tSched Ext.coeffHeight x) k)

/-- The complete facet, count, corner, area, and reference-hinge bridge for the actual records. -/
theorem reference_records (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : Output) (hr : Con.reference Ext.coeffHeight x = some o) (mask : W)
    (hroute : RouteValid (mesh x) mask (traversal (mesh x) mask)) :
    ∃ (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order),
      (∀ i, i < (recordInput x mask).length → fac i ∈ o.facets) ∧
      (recordInput x mask).length = 1798 + 2*srcN x ∧
      (∀ i, i < (recordInput x mask).length → ∀ k : Fin 3,
        Con.refPoint o (recordLabel x mask i k) =
          spatialCorner (facetTriangle (permValue (ord i) ((fac i).value 0))) k) ∧
      (∀ i, i < (recordInput x mask).length →
        DeterministicTreeChecker.face (recordInput x mask) i =
          physicalFacetTriangle (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k)
            (permValue (ord i) ((fac i).value (SectionI.TheoremT.tSched Ext.coeffHeight x)))) ∧
      (∀ i, i < (recordInput x mask).length →
        DeterministicTreeChecker.area (recordInput x mask) i = 2 * PointwiseEvaluation.value
          (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea (fac i))) ∧
      (∀ i, 0 < i → i < (recordInput x mask).length →
        (permValue (ord i) ((fac i).value 0)).p0 =
          spatialCorner (facetTriangle (permValue (ord (DeterministicTreeChecker.parent (recordInput x mask) i))
            ((fac (DeterministicTreeChecker.parent (recordInput x mask) i)).value 0)))
            (DeterministicTreeChecker.left (recordInput x mask) i) ∧
        (permValue (ord i) ((fac i).value 0)).p1 =
          spatialCorner (facetTriangle (permValue (ord (DeterministicTreeChecker.parent (recordInput x mask) i))
            ((fac (DeterministicTreeChecker.parent (recordInput x mask) i)).value 0)))
            (DeterministicTreeChecker.right (recordInput x mask) i)) := by
  obtain ⟨fac, ord, hs⟩ := record_facets x src hx o hr mask hroute
  have hRef := fun i hi => record_facet_reference x mask o i (fac i) (ord i) (hs i hi).2.1
  refine ⟨fac, ord, fun i hi => (hs i hi).1, record_count x src hx mask hroute,
    hRef, ?_, fun i hi => (hs i hi).2.2, ?_⟩
  · intro i hi
    exact record_facet_physical x src hx o hr mask hroute i hi (fac i) (ord i) (hs i hi).2.1
  · intro i hi0 hi
    have hlink := (record_input_valid x src hx mask hroute).2.2 i hi0 hi
    have hp := Nat.lt_trans hlink.1 hi
    have hlabels := record_labels_glued x src hx mask hroute i hi0 hi
    have h0 := hRef i hi 0
    have h1 := hRef i hi 1
    change Con.refPoint o (recordLabel x mask i 0) = (permValue (ord i) ((fac i).value 0)).p0 at h0
    change Con.refPoint o (recordLabel x mask i 1) = (permValue (ord i) ((fac i).value 0)).p1 at h1
    refine ⟨?_, ?_⟩
    · rw [← h0, hlabels.1]
      exact hRef _ hp _
    · rw [← h1, hlabels.2]
      exact hRef _ hp _

/-- Reference heights agree at both endpoints of every checked tree hinge. -/
theorem record_heights_glued (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output) (mask : W)
    (hroute : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi0 : 0 < i) (hi : i < (recordInput x mask).length) :
    recordHeight x o mask i 0 = recordHeight x o mask (DeterministicTreeChecker.parent (recordInput x mask) i)
      (DeterministicTreeChecker.left (recordInput x mask) i) ∧
    recordHeight x o mask i 1 = recordHeight x o mask (DeterministicTreeChecker.parent (recordInput x mask) i)
      (DeterministicTreeChecker.right (recordInput x mask) i) := by
  obtain ⟨h0,h1⟩ := record_labels_glued x src hx mask hroute i hi0 hi
  exact ⟨congrArg (fun v => (Con.refPoint o v).z) h0,
    congrArg (fun v => (Con.refPoint o v).z) h1⟩

end
end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.record_facets
#print axioms ConvexUnfolding.SectionJ.Labels.reference_records
#print axioms ConvexUnfolding.SectionJ.Labels.record_heights_glued
