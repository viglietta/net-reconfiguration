module

public import ConvexUnfolding.Nets.TheoremT.ReferenceDevelopment
public import ConvexUnfolding.Nets.Labels.ReferenceRecords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Ratios of the actual metric developments
A realized positive doubled area determines a signed ratio. This connects the
reference and physical metric developments to the exact ratios in body7.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionC

def clockwise (q : Triangle Rat) : Bool := decide (orient q.a q.b q.c<0)

theorem clockwise_eq (q r : Triangle Rat) (hq : Nondegenerate q) (hr : Nondegenerate r)
    (h : 0<orient q.a q.b q.c ↔ 0<orient r.a r.b r.c) : clockwise q=clockwise r := by
  unfold clockwise
  have he : (orient q.a q.b q.c<0)=(orient r.a r.b r.c<0) := by
    apply propext
    unfold Nondegenerate at hq hr
    grind
  simp only [he]

theorem realized_ratio (q : Triangle Rat) (d : MetricData) (hv : ValidMetric d)
    (hδ : 0<d.delta) (hm : Realizes q d) :
    HasRatio q (signMap (clockwise q) (d.p/d.s,d.delta/d.s)) := by
  obtain ⟨hs,hp,ht⟩ := hm
  simp only [embed_self] at hs hp ht
  have hsq : sq (sub q.b q.a)≠0 := by rw [hs]; exact hv.1
  have hz := zOf_ratio q.a q.b q.c hsq
  have ha : orient q.a q.b q.c*orient q.a q.b q.c=d.delta*d.delta := by
    have hl := lagrange (sub q.b q.a) (sub q.c q.a)
    have hd := hv.2
    rw [hs,hp,ht] at hl
    change det (sub q.b q.a) (sub q.c q.a)*det (sub q.b q.a) (sub q.c q.a)=_
    grind
  have he : zOf (sub q.b q.a) (sub q.c q.a)=signMap (clockwise q) (d.p/d.s,d.delta/d.s) := by
    unfold zOf
    rw [hs,hp]
    change (d.p/d.s,orient q.a q.b q.c/d.s)=_
    by_cases hn : orient q.a q.b q.c<0
    · have he : orient q.a q.b q.c = -d.delta := by
        rcases square_two_signs _ _ ha with h|h <;> grind
      simp only [clockwise, hn, decide_true, signMap, ↓reduceIte, conjP]
      rw [he]
      apply Prod.ext
      · rfl
      · simp only
        rw [Rat.div_def,Rat.div_def]
        grind
    · have he : orient q.a q.b q.c = d.delta := by
        rcases square_two_signs _ _ ha with h|h <;> grind
      simp only [clockwise, hn, decide_false, signMap, Bool.false_eq_true, ↓reduceIte]
      rw [he]
  rw [he] at hz
  exact hz

def facetFootprint (F : PointwiseStellarAlgebra.Facet) : Triangle Rat :=
  ⟨(F.p0.x,F.p0.y),(F.p1.x,F.p1.y),(F.p2.x,F.p2.y)⟩

theorem footprint_metric_ratio (q : Triangle Rat) (F : PointwiseStellarAlgebra.Facet)
    (hn : Nondegenerate (facetFootprint F)) (hm : Realizes q (flatMetric (facetFootprint F))) :
    HasRatio q (signMap (clockwise q) (absZ (faceU F) (faceV F))) := by
  have hδ : 0<(flatMetric (facetFootprint F)).delta := by
    have hp := abs_nonneg' (orient (facetFootprint F).a (facetFootprint F).b (facetFootprint F).c)
    have hz := flatMetric_delta_ne _ hn
    change 0<(orient (facetFootprint F).a (facetFootprint F).b (facetFootprint F).c).abs
    change (orient (facetFootprint F).a (facetFootprint F).b (facetFootprint F).c).abs≠0 at hz
    grind
  exact realized_ratio q (flatMetric (facetFootprint F)) (flatMetric_valid _ hn) hδ hm

theorem physical_metric_s (F : PointwiseStellarAlgebra.Facet) (s δ : Rat) :
    (spatialData (Labels.physicalFacetTriangle s F) δ).s=sq (faceU F)+(s*s)*(faceA F*faceA F) := by
  unfold spatialData sideU Labels.physicalFacetTriangle SectionB.RationalCircuitIdentities.physicalPoint
    RationalArea.sq3 RationalArea.dot3 RationalArea.sub3 faceU faceA sq dot
  simp only
  grind

theorem physical_metric_p (F : PointwiseStellarAlgebra.Facet) (s δ : Rat) :
    (spatialData (Labels.physicalFacetTriangle s F) δ).p=
      dot (faceU F) (faceV F)+(s*s)*(faceA F*faceB F) := by
  unfold spatialData sideU sideV Labels.physicalFacetTriangle SectionB.RationalCircuitIdentities.physicalPoint
    RationalArea.dot3 RationalArea.sub3 faceU faceV faceA faceB dot
  simp only
  grind

theorem physical_metric_ratio (q : Triangle Rat) (F : PointwiseStellarAlgebra.Facet) (s δ : Rat)
    (hδ : 0<δ) (ha : AreaCertificate (Labels.physicalFacetTriangle s F) δ)
    (hm : Develops q (Labels.physicalFacetTriangle s F)) :
    HasRatio q (signMap (clockwise q)
      (finalRatio (faceU F) (faceV F) (faceA F) (faceB F) (s*s) δ)) := by
  have h := realized_ratio q (spatialData (Labels.physicalFacetTriangle s F) δ)
    (spatialData_valid _ _ ha) hδ (develops_realizes q _ δ hm)
  rw [physical_metric_s,physical_metric_p] at h
  exact h

#print axioms realized_ratio
#print axioms footprint_metric_ratio
#print axioms physical_metric_ratio
end ConvexUnfolding.SectionJ.TheoremT
