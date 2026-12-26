module

public import ConvexUnfolding.Nets.TheoremT.S6
public import ConvexUnfolding.Nets.TheoremT.FullBody7

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Full Theorem T on the actual labelled reference development
The same concrete signed/permuted development supplies CorTF and the full
first-order expansion. The root similarity and both positive physical
coefficients are retained, together with actual reference heights and field.
No finite hub-row correctness is assumed or asserted here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionI.PropW
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.H1Cert.Hub
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.MaskAdapter

noncomputable section

/-- S6 before the per-face counterclockwise reordering. -/
theorem raw_reference_full_data (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (mask : W) (hroute : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask)) :
    let I := Labels.recordInput x mask
    let Rr := 16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N))
    ∃ (Bod Lay : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat),
      Unfolding I Bod ∧ Fib.RefTreeGeometry I (Labels.recordPoint x o mask) Lay ∧
      FirstOrderField I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
        (DeterministicTreeChecker.right I) Lay (Labels.recordHeight x o mask) U ∧
      CorTF I.length Bod Lay U (AdmW 4)
        (SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)) (SectionI.Fib.CT.G Ext.coeffHeight x o) ∧
      0<sq (rootFactor Bod Lay) ∧
      0<(1-tSched Ext.coeffHeight x*kappaRoot Lay (Labels.recordHeight x o mask))/sq (rootFactor Bod Lay) ∧
      0<tSched Ext.coeffHeight x/sq (rootFactor Bod Lay) ∧
      ThmTF I.length Bod Lay U (AdmW 4)
        ((1-tSched Ext.coeffHeight x*kappaRoot Lay (Labels.recordHeight x o mask))/sq (rootFactor Bod Lay))
        (tSched Ext.coeffHeight x/sq (rootFactor Bod Lay)) (SectionI.Fib.CT.G Ext.coeffHeight x o) ∧
      (∀ i, i<I.length →
        (0<orient (Bod i).a (Bod i).b (Bod i).c ∧ 0<orient (Lay i).a (Lay i).b (Lay i).c) ∨
        (orient (Bod i).a (Bod i).b (Bod i).c<0 ∧ orient (Lay i).a (Lay i).b (Lay i).c<0)) := by
  intro I Rr
  have hv := Labels.record_input_valid x src hx mask hroute
  let Bod := DeterministicTreeChecker.candidate I
  have hB : Unfolding I Bod := Development.candidate_unfolding_of_valid I hv
  have hnB : ∀ i, i<I.length → Nondegenerate (Bod i) := by
    intro i hi
    exact metric_nondegenerate _ _ (spatialData_valid _ _ (hv.2.1 i hi).2) (hv.2.1 i hi).2.1
      (develops_realizes _ _ _ (hB.2.1 i hi))
  obtain ⟨fac,ord,hfac,hcount,hRef,hPhys,hArea,_⟩ := Labels.reference_records x src hx o hr mask hroute
  let P := recordTriangle x o mask
  have hP : TreeGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) P := recordTriangle_glued x src hx o mask hroute
  have hPeq : ∀ i, i<I.length → P i=facetFootprint (permValue (ord i) ((fac i).value 0)) :=
    fun i hi => recordTriangle_facet x mask o i _ (hRef i hi)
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
        sq (sub (Labels.recordPoint x o mask i k) (Labels.recordPoint x o mask i l)) := by
    intro i hi k l
    have h := realizes_flat_edges (Lay i) (P i) (hmL i hi) k l
    change sq (sub (corner (Lay i) k) (corner (Lay i) l))=
      sq (sub (corner (recordTriangle x o mask i) k) (corner (recordTriangle x o mask i) l)) at h
    rwa [recordTriangle_corner,recordTriangle_corner] at h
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
  have hH := fun i hi => recordHeight_facet x mask o i _ (hRef i hi)
  have hHg := fun i h0 hi => Labels.record_heights_glued x src hx o mask hroute i h0 hi
  have hp := input_parent_lt I hv
  obtain ⟨U,hU⟩ := signed_firstOrder_exists I.length (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) Lay (Labels.recordHeight x o mask)
    fac ord flip hv.1 hp htL hnL hzL hd hsq hH hHg
  have hfactor := root_factor_positive Bod Lay (hnB 0 hv.1) (hnL 0 hv.1)
  have hRad := record_reference_radius x src hx o hr mask Lay htL hroot hmetric (Nat.le_of_eq hcount)
  have hT := corT_con_body7 Ext.coeffHeight x src hx o hr I.length (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) Lay Bod (rootFactor Bod Lay)
    (Labels.recordHeight x o mask) U fac ord flip hv.1 hp htL hB.1 hnL hfactor.1 hfactor.2
    (hinge_n1_pos _ (hnL 0 hv.1)) hHg hU hfac (Nat.le_of_eq hcount) hzL hzB hsq hH
    Rr 4 (by decide) (by decide) (Rat.le_refl) hRad
  have hFull := thmT_con_body7 Ext.coeffHeight x src hx o hr I.length (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) Lay Bod (rootFactor Bod Lay)
    (Labels.recordHeight x o mask) U fac ord flip hv.1 hp htL hB.1 hnL hfactor.1 hfactor.2
    (hinge_n1_pos _ (hnL 0 hv.1)) hHg hU hfac (Nat.le_of_eq hcount) hzL hzB hsq hH
    Rr 4 (by decide) (by decide) (Rat.le_refl) hRad
  refine ⟨Bod,Lay,U,hB,⟨htL,fun i hi k l => hmetric i hi l k,hoL⟩,hU,hT,hfactor.2,hFull.2.1,hFull.2.2.1,hFull.2.2.2.2,?_⟩
  intro i hi
  have hs := hSign i hi
  have hln := hnL i hi
  have hbn := hnB i hi
  unfold Nondegenerate at hln hbn
  grind

/-- The full expansion survives the S6 counterclockwise corner reordering. -/
theorem reference_full_data_of_route (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (mask : W) (hroute : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask)) :
    ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (C Γ s τ : Rat),
      Fib.TDataRef x mask X Lay V C Γ ∧ C<sideGap x ∧ Γ<rowGap x ∧ 0<s ∧ 0<τ ∧
      ThmTF (Labels.recordInput x mask).length X Lay V (AdmW 4) s τ Γ := by
  let I := Labels.recordInput x mask
  let Rr := 16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N))
  let C := SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)
  let Γ := SectionI.Fib.CT.G Ext.coeffHeight x o
  obtain ⟨Bod,Lay,U,hB,hRef,hU,hT,_,hs,hτ,hFull,hsg⟩ := raw_reference_full_data x src hx o hr mask hroute
  have hd : SectionI.Fib.CT.DevData (Labels.mesh x) mask Bod Lay U 4 C Γ := ⟨hB,hT⟩
  have hD := SectionI.Fib.FwdB2.tData2_of_devData (Labels.mesh x) mask Bod Lay U 4 C Γ hd (by decide) hsg
  have hc : I.length≤1798+2*srcN x := Nat.le_of_eq (Labels.record_count x src hx mask hroute)
  have hDL := body7_depth_bound Ext.coeffHeight x o I.length hc
  have hR0 : 0≤Rr := Rat.mul_nonneg (by decide) (power_nonneg _)
  have hGaps := thresholds_con7 Ext.coeffHeight x src hx o hr 4 Rr (I.length-1)
    (by decide) (by decide) hR0 (Rat.le_refl) hDL
  refine ⟨SectionI.Fib.CP.pX (SectionI.Fib.FwdB2.sgnP Lay) Bod,
    SectionI.Fib.CP.pX (SectionI.Fib.FwdB2.sgnP Lay) Lay,
    SectionI.Fib.CP.pV (SectionI.Fib.FwdB2.sgnP Lay) U,C,Γ,_,_,
    ⟨hD,⟨o,Lay,U,hr,hRef,hU,rfl,rfl⟩⟩,hGaps.1,hGaps.2,hs,hτ,?_⟩
  exact thmTF_permute I.length Bod Lay U 4 _ _ Γ hFull
    (SectionI.Fib.FwdB2.sgnP Lay) (SectionI.Fib.FwdB2.sgnP_perm Lay)

#print axioms raw_reference_full_data
#print axioms reference_full_data_of_route
end
end ConvexUnfolding.SectionJ.TheoremT
