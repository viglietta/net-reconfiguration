module

public import ConvexUnfolding.Nets.Unfoldings.SourceOrders
public import ConvexUnfolding.Nets.Unfoldings.RouteGlue

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Literal source hinges inside the actual checker development
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI
  ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.CT ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionJ.Fib ConvexUnfolding.SectionG.SourcePatchLabels
  ConvexUnfolding.SectionG.SourcePatchDual
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

theorem actual_record_labels_injective (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (i : Nat) (hi : i<trF (Labels.mesh x) mask) (a b : Fin 3)
    (h : RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask i a=
      RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask i b) : a=b := by
  rw [Labels.labT_eq_recordLabel x src hx mask hr i hi a,
    Labels.labT_eq_recordLabel x src hx mask hr i hi b] at h
  exact three_labels_injective _ (Labels.record_labels_distinct x src hx mask hr i hi) a b h

theorem source_order_hinges (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (i k : Nat) (hi : i<srcN x) (hk : k<3)
    (hb : mask.getD (srcPos (srcN x) (3*i+k)) false=true) :
    let f := (patchEnds (srcN x) i k).1
    let g := (patchEnds (srcN x) i k).2
    let Q := fun f => permute (ord f) (q (Labels.faceInTree x mask f))
    let P := SourceFlat.face (srcN x) (Ext.refP o)
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      corner (Q f) a=corner (Q g) c ∧ corner (Q f) b=corner (Q g) d ∧
      corner (P f) a=corner (P g) c ∧ corner (P f) b=corner (P g) d ∧
      Opposite (corner (Q f) a) (corner (Q f) b)
        (corner (Q f) (remaining a b)) (corner (Q g) (remaining c d)) ∧
      Opposite (corner (P f) a) (corner (P f) b)
        (corner (P f) (remaining a b)) (corner (P g) (remaining c d)) := by
  obtain ⟨_,hf,hg,_⟩ := label_incidence (srcN x) i k hi hk
  obtain ⟨a,b,c,d,hab,hcd,ha,hb',hc,hd,ho⟩ := SourceFlat.hinge_labelled (srcN x) (Ext.refP o)
    (SourceFlat.reference_roots Ext.coeffHeight x src hx o href).1
    (SourceFlat.reference_roots Ext.coeffHeight x src hx o href).2.1
    (SourceFlat.reference_descends Ext.coeffHeight x src hx o href) i k hi hk
  obtain ⟨he,heq,hfaces⟩ := source_record_edge x src hx mask i k hi hk
  have hl : ∀ f, f≤2*srcN x → ∀ a : Fin 3,
      RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask
        (Labels.faceInTree x mask f) ((ord f).index a)=SourceFlat.label (srcN x) f a := by
    intro f hff a
    rw [Labels.labT_eq_recordLabel x src hx mask hr _
      (TheoremT.full_face_tree_lt x src hx mask hr f (by unfold Ext.nFaces; omega))]
    exact hord f hff a
  have hla := (hl _ hf a).trans ha
  have hlb := (hl _ hf b).trans hb'
  have hlc := (hl _ hg c).trans hc
  have hld := (hl _ hg d).trans hd
  rw [← heq] at hla hlb hlc hld
  have hG : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask))
      (fun i k => corner (q i) k) := by
    intro t ht0 htt
    exact ⟨(hq.1 t ht0 htt).2.1,(hq.1 t ht0 htt).2.2⟩
  have hgl := retained_route_label_glue (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
    (Labels.labelOfData (Labels.data x)) (fun i k => corner (q i) k) hG
    (actual_record_labels_injective x src hx mask hr) _ he hb _ _ hfaces _ _ _ _ hla hlb hlc hld
  have hop := retained_route_label_opposite (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
    (Labels.labelOfData (Labels.data x)) q hq.1 hq.2.2
    (actual_record_labels_injective x src hx mask hr) _ he hb _ _ hfaces _ _ _ _ hla hlb hlc hld
  refine ⟨a,b,c,d,hab,hcd,?_,?_,?_,?_,?_,ho⟩
  · simpa only [corner_permute] using hgl.1
  · simpa only [corner_permute] using hgl.2
  · rw [SourceFlat.corner_face,SourceFlat.corner_face,ha,hc]
  · rw [SourceFlat.corner_face,SourceFlat.corner_face,hb',hd]
  · simpa only [corner_permute,index_remaining _ _ _ hab,index_remaining _ _ _ hcd] using hop

#print axioms source_order_hinges
end
end ConvexUnfolding.SectionJ.Development
