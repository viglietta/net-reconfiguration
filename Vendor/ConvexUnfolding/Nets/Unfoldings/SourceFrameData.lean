module

public import ConvexUnfolding.Nets.Unfoldings.OrientedPullback
public import ConvexUnfolding.Nets.Unfoldings.SourceField
public import ConvexUnfolding.Nets.TheoremT.ActualFullReference

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual theorem-T data with literal source coordinates
The complete checker unfolding, its first-order field, the full expansion,
and all source corner orders share one inverse rigid frame.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.H1Cert.Hub
  ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Fib
  ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule

noncomputable section

theorem source_frame_full_data (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference Ext.coeffHeight x=some o) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (hp : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask)) :
    let I := Labels.recordInput x mask
    let Rr := 16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N))
    let C := SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)
    let Γ := SectionI.Fib.CT.G Ext.coeffHeight x o
    ∃ (Bod Lay : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
      (ord : Nat → Order) (scale step : Rat),
      Unfolding I Bod ∧ RefTreeGeometry I (Labels.recordPoint x o mask) Lay ∧
      FirstOrderField I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
        (DeterministicTreeChecker.right I) Lay (Labels.recordHeight x o mask) U ∧
      CorTF I.length Bod Lay U (AdmW 4) C Γ ∧
      ThmTF I.length Bod Lay U (AdmW 4) scale step Γ ∧ 0<scale ∧ 0<step ∧
      C<sideGap x ∧ Γ<rowGap x ∧
      (∀ f, f≤2*srcN x → ∀ k : Fin 3,
        Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
          SourceFlat.label (srcN x) f k) ∧
      (∀ f, f≤2*srcN x → permute (ord f) (Lay (Labels.faceInTree x mask f))=
        SourceFlat.face (srcN x) (Ext.refP o) f) ∧
      (∀ f, f≤2*srcN x →
        0<orient (permute (ord f) (Bod (Labels.faceInTree x mask f))).a
          (permute (ord f) (Bod (Labels.faceInTree x mask f))).b
          (permute (ord f) (Bod (Labels.faceInTree x mask f))).c) ∧
      FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
        (fun f k => Ext.refH o (SourceFlat.label (srcN x) f k)) 0
        (fun f k => U (Labels.faceInTree x mask f) ((ord f).index k)) := by
  intro I Rr C Γ
  obtain ⟨B,L,V,hB,hL,hV,hT,_,ha,hb,hFull,hsg⟩ :=
    raw_reference_full_data x src hx o href mask hr
  obtain ⟨ord,hord,hplace⟩ := source_patch_placement x src hx mask hr o href L hL hp
  let s := SourceFlat.face (srcN x) (Ext.refP o) 0
  let t := permute (ord 0) (L (Labels.faceInTree x mask 0))
  have hs : Nondegenerate s := by
    have h := SourceFlat.reference_source_positive Ext.coeffHeight x src hx o href 0 (by omega)
    change orient s.a s.b s.c≠0
    change 0<orient s.a s.b s.c at h
    exact Rat.ne_of_gt h
  have hg : RootGram s t := rootGram_of_corner_metrics t s
    (source_order_metric x src hx mask hr o L hL ord hord 0 (by omega))
  let X := inverseLayout s t B
  let Q := inverseLayout s t L
  let U := pulledField s t V
  have hQ : ∀ f, f≤2*srcN x → permute (ord f) (Q (Labels.faceInTree x mask f))=
      SourceFlat.face (srcN x) (Ext.refP o) f := by
    intro f hf
    have hk : ∀ k : Fin 3, corner (permute (ord f) (Q (Labels.faceInTree x mask f))) k=
        corner (SourceFlat.face (srcN x) (Ext.refP o) f) k := by
      intro k
      rw [corner_permute,SourceFlat.corner_face]
      exact inverseLayout_source_corners (srcN x) (Ext.refP o) L (Labels.faceInTree x mask)
        ord s t hs hg hplace f hf k
    exact triangle_eq_of_hinge_corners _ _ 0 1 (by decide) (hk 0) (hk 1) (hk _)
  have hXs : ∀ f, f≤2*srcN x →
      0<orient (permute (ord f) (X (Labels.faceInTree x mask f))).a
        (permute (ord f) (X (Labels.faceInTree x mask f))).b
        (permute (ord f) (X (Labels.faceInTree x mask f))).c := by
    intro f hf
    apply inverse_permuted_positive s t hs hg (ord f) _ _
      (hsg _ (full_face_tree_lt x src hx mask hr f (by unfold Ext.nFaces; omega)))
    change 0<orient (permute (ord f) (Q (Labels.faceInTree x mask f))).a
      (permute (ord f) (Q (Labels.faceInTree x mask f))).b
      (permute (ord f) (Q (Labels.faceInTree x mask f))).c
    rw [hQ f hf]
    exact SourceFlat.reference_source_positive Ext.coeffHeight x src hx o href f hf
  have hc : I.length≤1798+2*srcN x := Nat.le_of_eq (Labels.record_count x src hx mask hr)
  have hDL := body7_depth_bound Ext.coeffHeight x o I.length hc
  have hR0 : 0≤Rr := Rat.mul_nonneg (by decide) (power_nonneg _)
  have hGaps := thresholds_con7 Ext.coeffHeight x src hx o href 4 Rr (I.length-1)
    (by decide) (by decide) hR0 (Rat.le_refl) hDL
  refine ⟨X,Q,U,ord,_,_,unfolding_pullback s t hs hg I B hB,
    refGeometry_pullback s t hs hg I _ L hL,
    firstOrder_pullback s t hs hg I.length _ _ _ L _ V hV,
    corT_pullback s t hs hg I.length B L V (AdmW 4) (fun _ h => h.1) C Γ hT,
    theoremT_pullback s t hs hg I.length B L V (AdmW 4) (fun _ h => h.1) _ _ Γ hFull,
    ha,hb,hGaps.1,hGaps.2,hord,hQ,hXs,?_⟩
  exact source_order_field_strain x src hx mask hr o L V hV.2 ord hord s t hplace

#print axioms source_frame_full_data
end
end ConvexUnfolding.SectionJ.Development
