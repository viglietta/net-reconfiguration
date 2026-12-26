module

public import ConvexUnfolding.Nets.TheoremT.ReferenceField
public import ConvexUnfolding.Nets.TheoremT.ReferenceRadius
public import ConvexUnfolding.Nets.TheoremT.RadiusThresholds
public import ConvexUnfolding.Nets.Fibers.ReferenceData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# S6 on the actual checker tree: reference geometry and field
All facet orders, footprint metrics and heights are tied to the same reference
output. No acceptance or nonoverlap premise enters this construction.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionC
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.MaskAdapter

noncomputable section

def recordTriangle (x : W) (o : SectionD.BinarySourceAssembly.Output) (mask : W) (i : Nat) : Triangle Rat :=
  ⟨Labels.recordPoint x o mask i 0,Labels.recordPoint x o mask i 1,Labels.recordPoint x o mask i 2⟩

theorem recordTriangle_corner (x : W) (o : SectionD.BinarySourceAssembly.Output) (mask : W)
    (i : Nat) (k : Fin 3) : corner (recordTriangle x o mask i) k=Labels.recordPoint x o mask i k := by
  have hk : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hk with rfl|rfl|rfl <;> rfl

theorem recordTriangle_facet (x mask : W) (o : SectionD.BinarySourceAssembly.Output) (i : Nat)
    (F : PointwiseStellarAlgebra.Facet)
    (h : ∀ k : Fin 3, Con.refPoint o (Labels.recordLabel x mask i k)=spatialCorner (Labels.facetTriangle F) k) :
    recordTriangle x o mask i=facetFootprint F := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change Con.refPoint o (Labels.recordLabel x mask i 0)=F.p0 at h0
  change Con.refPoint o (Labels.recordLabel x mask i 1)=F.p1 at h1
  change Con.refPoint o (Labels.recordLabel x mask i 2)=F.p2 at h2
  unfold recordTriangle Labels.recordPoint facetFootprint
  rw [h0,h1,h2]

theorem recordTriangle_glued (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask)) :
    TreeGlued (Labels.recordInput x mask).length (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) (recordTriangle x o mask) := by
  intro i hi0 hi
  have hlink := (Labels.record_input_valid x src hx mask hr).2.2 i hi0 hi
  have hl := Labels.record_labels_glued x src hx mask hr i hi0 hi
  refine ⟨hlink.1,?_,?_⟩
  · change Labels.recordPoint x o mask i 0=corner _ _
    rw [recordTriangle_corner]
    unfold Labels.recordPoint
    rw [hl.1]
  · change Labels.recordPoint x o mask i 1=corner _ _
    rw [recordTriangle_corner]
    unfold Labels.recordPoint
    rw [hl.2]

theorem recordHeight_facet (x mask : W) (o : SectionD.BinarySourceAssembly.Output) (i : Nat)
    (F : PointwiseStellarAlgebra.Facet)
    (h : ∀ k : Fin 3, Con.refPoint o (Labels.recordLabel x mask i k)=spatialCorner (Labels.facetTriangle F) k) :
    faceA F=Labels.recordHeight x o mask i 1-Labels.recordHeight x o mask i 0 ∧
    faceB F=Labels.recordHeight x o mask i 2-Labels.recordHeight x o mask i 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change Con.refPoint o (Labels.recordLabel x mask i 0)=F.p0 at h0
  change Con.refPoint o (Labels.recordLabel x mask i 1)=F.p1 at h1
  change Con.refPoint o (Labels.recordLabel x mask i 2)=F.p2 at h2
  unfold faceA faceB Labels.recordHeight
  rw [h0,h1,h2]
  exact ⟨rfl,rfl⟩

/-- S6 before the per-face counterclockwise reordering. -/
theorem raw_reference_data (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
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
  refine ⟨Bod,Lay,U,hB,⟨htL,fun i hi k l => hmetric i hi l k,hoL⟩,hU,hT,?_⟩
  intro i hi
  have hs := hSign i hi
  have hln := hnL i hi
  have hbn := hnB i hi
  unfold Nondegenerate at hln hbn
  grind

#print axioms raw_reference_data
end
end ConvexUnfolding.SectionJ.TheoremT
