module

public import ConvexUnfolding.Nets.Canonical.ViewGeometry

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Full perturbation expansion for actual open body views

The actual view's checker development and the same fixed reference output
supply the existing body7 estimates. The theorem retains the positive
physical coefficients and the full first-order expansion. Separation remains
a distinct analytic obligation; this theorem does not assume it.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionI.PropW
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.H1Cert.Hub
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.MaskAdapter
  ConvexUnfolding.SectionJ.TheoremT

noncomputable section

/-- Full body7 and first-order expansion on the actual records of an open view. -/
theorem view_reference_full_data (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hm : MeshValid (bodyView x A g).1)
    (hroute : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (hCount : (viewInput x A g).length ≤ 1798+2*srcN x) :
    let I := viewInput x A g
    let Rr := 16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N))
    ∃ (Bod Lay : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat),
      Unfolding I Bod ∧ Fib.RefTreeGeometry I (viewPoint x A g o) Lay ∧
      FirstOrderField I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
        (DeterministicTreeChecker.right I) Lay (viewHeight x A g o) U ∧
      CorTF I.length Bod Lay U (AdmW 4)
        (SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)) (SectionI.Fib.CT.G Ext.coeffHeight x o) ∧
      0<sq (rootFactor Bod Lay) ∧
      0<(1-tSched Ext.coeffHeight x*kappaRoot Lay (viewHeight x A g o))/sq (rootFactor Bod Lay) ∧
      0<tSched Ext.coeffHeight x/sq (rootFactor Bod Lay) ∧
      ThmTF I.length Bod Lay U (AdmW 4)
        ((1-tSched Ext.coeffHeight x*kappaRoot Lay (viewHeight x A g o))/sq (rootFactor Bod Lay))
        (tSched Ext.coeffHeight x/sq (rootFactor Bod Lay)) (SectionI.Fib.CT.G Ext.coeffHeight x o) ∧
      (∀ i, i<I.length →
        (0<orient (Bod i).a (Bod i).b (Bod i).c ∧ 0<orient (Lay i).a (Lay i).b (Lay i).c) ∨
        (orient (Bod i).a (Bod i).b (Bod i).c<0 ∧ orient (Lay i).a (Lay i).b (Lay i).c<0)) := by
  intro I Rr
  have hv := view_input_valid x A g hm hroute
  let Bod := DeterministicTreeChecker.candidate I
  have hB : Unfolding I Bod := Development.candidate_unfolding_of_valid I hv
  have hnB : ∀ i, i<I.length → Nondegenerate (Bod i) := by
    intro i hi
    exact metric_nondegenerate _ _ (spatialData_valid _ _ (hv.2.1 i hi).2) (hv.2.1 i hi).2.1
      (develops_realizes _ _ _ (hB.2.1 i hi))
  obtain ⟨fac,ord,hfac,hcount,hRef,hPhys,hArea,_⟩ := view_reference_records x src hx o hr A g hA hm hroute
  let P := viewTriangle x A g o
  have hP : TreeGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) P := viewTriangle_glued x src hx A g o hA hm hroute
  have hPeq : ∀ i, i<I.length → P i=facetFootprint (permValue (ord i) ((fac i).value 0)) :=
    fun i hi => viewTriangle_facet x A g o i _ (hRef i hi)
  have hd : ∀ i, i<I.length → det (faceU (permValue (ord i) ((fac i).value 0)))
      (faceV (permValue (ord i) ((fac i).value 0)))≠0 :=
    fun i hi => perm_det_ne Ext.coeffHeight x src hx o hr (fac i) (hfac i hi) (ord i)
  have hnP : ∀ i, i<I.length → Nondegenerate (P i) := by
    intro i hi
    rw [hPeq i hi]
    exact hd i hi
  obtain ⟨Lay,htL,hmL,hoL,hroot,hnL,hSign⟩ := reference_development I.length
    (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I)
    P Bod hv.1 hP (fun i h0 hi => (hv.2.2 i h0 hi).2.1) hnP hB.1 hB.2.2 hnB
  have hmetric : ∀ i, i<I.length → ∀ k l : Fin 3,
      sq (sub (corner (Lay i) k) (corner (Lay i) l))=
        sq (sub (viewPoint x A g o i k) (viewPoint x A g o i l)) := by
    intro i hi k l
    have h := realizes_flat_edges (Lay i) (P i) (hmL i hi) k l
    change sq (sub (corner (Lay i) k) (corner (Lay i) l))=
      sq (sub (corner (viewTriangle x A g o i) k) (corner (viewTriangle x A g o i) l)) at h
    rwa [viewTriangle_corner,viewTriangle_corner] at h
  have hmf : ∀ i, i<I.length → Realizes (Lay i) (flatMetric (facetFootprint (permValue (ord i) ((fac i).value 0)))) := by
    intro i hi
    rw [← hPeq i hi]
    exact hmL i hi
  let flip := fun i => clockwise (Bod i)
  have hflip : ∀ i, i<I.length → clockwise (Lay i)=flip i := fun i hi =>
    clockwise_eq _ _ (hnL i hi) (hnB i hi) (hSign i hi)
  have hzL : ∀ i, i<I.length → HasRatio (Lay i) (refZ7 fac ord flip i) := by
    intro i hi
    have hn : Nondegenerate (facetFootprint (permValue (ord i) ((fac i).value 0))) := hd i hi
    have h := footprint_metric_ratio _ _ hn (hmf i hi)
    rw [hflip i hi] at h
    exact h
  have hzB : ∀ i, i<I.length → HasRatio (Bod i) (bodZ7 (tSched Ext.coeffHeight x) fac ord flip i) := by
    intro i hi
    have hm := hB.2.1 i hi
    have ha := (hv.2.1 i hi).2
    have hδ := (hv.2.1 i hi).1
    rw [hPhys i hi] at hm
    rw [hPhys i hi,hArea i hi] at ha
    rw [hArea i hi] at hδ
    exact physical_metric_ratio _ _ _ _ hδ ha hm
  have hsq : ∀ i, i<I.length → sq (hingeVec Lay i)=sq (faceU (permValue (ord i) ((fac i).value 0))) := by
    intro i hi
    have h := (hmf i hi).1
    rw [embed_self] at h
    exact h
  have hH := fun i hi => viewHeight_facet x A g o i _ (hRef i hi)
  have hHg := fun i h0 hi => view_heights_glued x src hx A g o hA hm hroute i h0 hi
  have hp := input_parent_lt I hv
  obtain ⟨U,hU⟩ := signed_firstOrder_exists I.length (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) Lay (viewHeight x A g o)
    fac ord flip hv.1 hp htL hnL hzL hd hsq hH hHg
  have hfactor := root_factor_positive Bod Lay (hnB 0 hv.1) (hnL 0 hv.1)
  have hRad := view_reference_radius x src hx o hr A g Lay htL hroot hmetric hCount
  have hT := corT_con_body7 Ext.coeffHeight x src hx o hr I.length (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) Lay Bod (rootFactor Bod Lay)
    (viewHeight x A g o) U fac ord flip hv.1 hp htL hB.1 hnL hfactor.1 hfactor.2
    (hinge_n1_pos _ (hnL 0 hv.1)) hHg hU hfac hCount hzL hzB hsq hH
    Rr 4 (by decide) (by decide) (Rat.le_refl) hRad
  have hFull := thmT_con_body7 Ext.coeffHeight x src hx o hr I.length (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) Lay Bod (rootFactor Bod Lay)
    (viewHeight x A g o) U fac ord flip hv.1 hp htL hB.1 hnL hfactor.1 hfactor.2
    (hinge_n1_pos _ (hnL 0 hv.1)) hHg hU hfac hCount hzL hzB hsq hH
    Rr 4 (by decide) (by decide) (Rat.le_refl) hRad
  refine ⟨Bod,Lay,U,hB,⟨htL,fun i hi k l => hmetric i hi l k,hoL⟩,hU,hT,hfactor.2,hFull.2.1,hFull.2.2.1,hFull.2.2.2.2,?_⟩
  intro i hi
  have hs := hSign i hi
  have hln := hnL i hi
  have hbn := hnB i hi
  unfold Nondegenerate at hln hbn
  grind


#print axioms view_reference_full_data
end
end ConvexUnfolding.SectionJ.Canonical
