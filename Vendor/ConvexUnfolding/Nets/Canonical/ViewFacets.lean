module

public import ConvexUnfolding.Nets.Canonical.ViewLabels

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# One reference output for an actual open body view

The same supplied output owns every facet selected for a view record. The
corner order composes the body's label sorting with the view traversal order.
Expression equality precedes both reference and scheduled physical evaluation;
the body's doubled-area convention is preserved exactly.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionD.BinarySourceAssembly
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionJ.TheoremT

noncomputable section

def viewPoint (x : W) (A : List Nat) (g : Edge → Bool) (o : Output)
    (i : Nat) (k : Fin 3) : TriangleSemantics.Point Rat :=
  Ext.refP o (viewLabel x A g i k)

def viewHeight (x : W) (A : List Nat) (g : Edge → Bool) (o : Output)
    (i : Nat) (k : Fin 3) : Rat := Ext.refH o (viewLabel x A g i k)

theorem view_corner_physical (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output)
    (houtput : Con.reference Ext.coeffHeight x = some o) (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) (k : Fin 3) :
    spatialCorner (DeterministicTreeChecker.face (viewInput x A g) i) k =
      Con.physicalPoint o (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k) (viewLabel x A g i k) := by
  have hlt := view_label_lt x src hx A g hA hr i hi k
  rw [Labels.points_body x o houtput, List.length_map, List.length_range] at hlt
  rw [view_corner x src hx A g hA hr i hi k, Labels.points_body x o houtput]
  exact Val.pointAt_map_range _ _ _ hlt

theorem view_facet (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : Output) (houtput : Con.reference Ext.coeffHeight x = some o)
    (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) :
    ∃ (f : LiteralStellarBirth.EFacet) (p : Order), f ∈ o.facets ∧
      (∀ k : Fin 3, Con.vertexE3 o (viewLabel x A g i k) = Labels.exprAt f (p.index k)) ∧
      DeterministicTreeChecker.area (viewInput x A g) i = 2 * PointwiseEvaluation.value
        (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea f) := by
  obtain ⟨q, f, hq, hf, hlabel, harea⟩ := Labels.body_face_facet x src hx o houtput
    (viewSource x A g i) (view_source_lt x A g hA hr i hi)
  obtain ⟨s, hs⟩ := Labels.sort_order q
  let v := visitAt (viewRoute x A g) i
  refine ⟨f, Labels.composeOrder s v.order, hf, ?_, ?_⟩
  · intro k
    change Con.vertexE3 o (Strong.BodyFacets.labAt
      ((faceLabels (Labels.data x)).getD (viewSource x A g i) ⟨0,0,0⟩) (v.order.index k)) = _
    rw [hlabel, hs, Labels.composeOrder_index]
    exact (Labels.facet_vertex_expr x src hx o houtput q f hq _).2
  · have hi' : i < (viewRoute x A g).length := by simpa only [viewInput, records_length] using hi
    rw [viewInput, area_record _ _ _ hi', view_source_face x A g hr i hi]
    exact harea

theorem view_facets (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : Output) (houtput : Con.reference Ext.coeffHeight x = some o)
    (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hm : MeshValid (bodyView x A g).1)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g)) :
    ∃ (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order),
      ∀ i, i < (viewInput x A g).length → fac i ∈ o.facets ∧
        (∀ k : Fin 3, Con.vertexE3 o (viewLabel x A g i k) = Labels.exprAt (fac i) ((ord i).index k)) ∧
        DeterministicTreeChecker.area (viewInput x A g) i = 2 * PointwiseEvaluation.value
          (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea (fac i)) := by
  obtain ⟨f0,p0,_⟩ := view_facet x src hx o houtput A g hA hr 0
    (view_input_valid x A g hm hr).1
  have hex : ∀ i, ∃ fp : LiteralStellarBirth.EFacet × Order,
      i < (viewInput x A g).length → fp.1 ∈ o.facets ∧
        (∀ k : Fin 3, Con.vertexE3 o (viewLabel x A g i k) = Labels.exprAt fp.1 (fp.2.index k)) ∧
        DeterministicTreeChecker.area (viewInput x A g) i = 2 * PointwiseEvaluation.value
          (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea fp.1) := by
    intro i
    by_cases hi : i < (viewInput x A g).length
    · obtain ⟨f,p,h⟩ := view_facet x src hx o houtput A g hA hr i hi
      exact ⟨(f,p), fun _ => h⟩
    · exact ⟨(f0,p0), fun h => False.elim (hi h)⟩
  let sel := fun i => Classical.choose (hex i)
  exact ⟨fun i => (sel i).1, fun i => (sel i).2, fun i hi => Classical.choose_spec (hex i) hi⟩

theorem view_facet_value (x : W) (A : List Nat) (g : Edge → Bool) (o : Output) (i : Nat)
    (f : LiteralStellarBirth.EFacet) (p : Order)
    (he : ∀ k : Fin 3, Con.vertexE3 o (viewLabel x A g i k) = Labels.exprAt f (p.index k))
    (u : Rat) (k : Fin 3) :
    (Con.vertexE3 o (viewLabel x A g i k)).value u =
      spatialCorner (Labels.facetTriangle (permValue p (f.value u))) k := by
  rw [he k]
  exact Labels.exprAt_value p f u k

theorem view_facet_reference (x : W) (A : List Nat) (g : Edge → Bool) (o : Output) (i : Nat)
    (f : LiteralStellarBirth.EFacet) (p : Order)
    (he : ∀ k : Fin 3, Con.vertexE3 o (viewLabel x A g i k) = Labels.exprAt f (p.index k))
    (k : Fin 3) : Con.refPoint o (viewLabel x A g i k) =
      spatialCorner (Labels.facetTriangle (permValue p (f.value 0))) k := by
  rw [Val.refPoint_value]
  exact view_facet_value x A g o i f p he 0 k

theorem view_facet_physical (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output)
    (houtput : Con.reference Ext.coeffHeight x = some o) (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length)
    (f : LiteralStellarBirth.EFacet) (p : Order)
    (he : ∀ k : Fin 3, Con.vertexE3 o (viewLabel x A g i k) = Labels.exprAt f (p.index k)) :
    DeterministicTreeChecker.face (viewInput x A g) i =
      Labels.physicalFacetTriangle (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k)
        (permValue p (f.value (SectionI.TheoremT.tSched Ext.coeffHeight x))) := by
  apply Labels.spatialTriangle_eq_of_corners
  intro k
  rw [view_corner_physical x src hx o houtput A g hA hr i hi k, Labels.physical_facet_corner]
  exact congrArg (SectionB.RationalCircuitIdentities.physicalPoint
    (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k))
      (view_facet_value x A g o i f p he (SectionI.TheoremT.tSched Ext.coeffHeight x) k)

/-- Fixed-output facet membership, corner order, area and reference hinges for an open view. -/
theorem view_reference_records (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : Output)
    (houtput : Con.reference Ext.coeffHeight x = some o) (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hm : MeshValid (bodyView x A g).1)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g)) :
    ∃ (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order),
      (∀ i, i < (viewInput x A g).length → fac i ∈ o.facets) ∧
      (viewInput x A g).length = A.length ∧
      (∀ i, i < (viewInput x A g).length → ∀ k : Fin 3,
        Con.refPoint o (viewLabel x A g i k) =
          spatialCorner (Labels.facetTriangle (permValue (ord i) ((fac i).value 0))) k) ∧
      (∀ i, i < (viewInput x A g).length →
        DeterministicTreeChecker.face (viewInput x A g) i =
          Labels.physicalFacetTriangle (Con.squeezeOf (Con.schedule Ext.coeffHeight x).k)
            (permValue (ord i) ((fac i).value (SectionI.TheoremT.tSched Ext.coeffHeight x)))) ∧
      (∀ i, i < (viewInput x A g).length →
        DeterministicTreeChecker.area (viewInput x A g) i = 2 * PointwiseEvaluation.value
          (SectionI.TheoremT.tSched Ext.coeffHeight x) (LiteralBodyCertificate.physicalArea (fac i))) ∧
      (∀ i, 0 < i → i < (viewInput x A g).length →
        (permValue (ord i) ((fac i).value 0)).p0 =
          spatialCorner (Labels.facetTriangle (permValue (ord (DeterministicTreeChecker.parent (viewInput x A g) i))
            ((fac (DeterministicTreeChecker.parent (viewInput x A g) i)).value 0)))
            (DeterministicTreeChecker.left (viewInput x A g) i) ∧
        (permValue (ord i) ((fac i).value 0)).p1 =
          spatialCorner (Labels.facetTriangle (permValue (ord (DeterministicTreeChecker.parent (viewInput x A g) i))
            ((fac (DeterministicTreeChecker.parent (viewInput x A g) i)).value 0)))
            (DeterministicTreeChecker.right (viewInput x A g) i)) := by
  obtain ⟨fac, ord, hs⟩ := view_facets x src hx o houtput A g hA hm hr
  have hRef := fun i hi => view_facet_reference x A g o i (fac i) (ord i) (hs i hi).2.1
  refine ⟨fac, ord, fun i hi => (hs i hi).1, view_count x A g hr,
    hRef, ?_, fun i hi => (hs i hi).2.2, ?_⟩
  · exact fun i hi => view_facet_physical x src hx o houtput A g hA hr i hi (fac i) (ord i) (hs i hi).2.1
  · intro i hi0 hi
    have hl := (view_input_valid x A g hm hr).2.2 i hi0 hi
    have hp := Nat.lt_trans hl.1 hi
    have hlabels := view_labels_glued x src hx A g hA hm hr i hi0 hi
    have h0 := hRef i hi 0
    have h1 := hRef i hi 1
    change Con.refPoint o (viewLabel x A g i 0) = (permValue (ord i) ((fac i).value 0)).p0 at h0
    change Con.refPoint o (viewLabel x A g i 1) = (permValue (ord i) ((fac i).value 0)).p1 at h1
    refine ⟨?_, ?_⟩
    · rw [← h0, hlabels.1]
      exact hRef _ hp _
    · rw [← h1, hlabels.2]
      exact hRef _ hp _

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.view_reference_records
