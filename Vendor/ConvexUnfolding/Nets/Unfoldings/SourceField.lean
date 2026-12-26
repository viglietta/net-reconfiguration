module

public import ConvexUnfolding.Nets.Unfoldings.FieldNormalize

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual source field in the common literal reference frame
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI
  ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.CT ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionJ.Fib ConvexUnfolding.SectionG.SourcePatchLabels
  ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

def sourceFrameField (s t : Triangle Rat) (x mask : W) (ord : Nat → Order)
    (U : Nat → Fin 3 → Point Rat) (f : Nat) (k : Fin 3) : Point Rat :=
  pullVector s t (U (Labels.faceInTree x mask f) ((ord f).index k))

theorem source_order_field_strain (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (q : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldStrain (Labels.recordInput x mask).length q (Labels.recordHeight x o mask) 0 U)
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (s t : Triangle Rat)
    (hplace : ∀ f, f≤2*srcN x → permute (ord f) (q (Labels.faceInTree x mask f))=
      mapTriangle (normalize s t) (SourceFlat.face (srcN x) (Ext.refP o) f)) :
    FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
      (fun f k => Ext.refH o (SourceFlat.label (srcN x) f k)) 0
      (sourceFrameField s t x mask ord U) := by
  intro f hf k l
  have hff : f≤2*srcN x := by omega
  have hs : ∀ a b : Fin 3,
      2*dot (sub (corner (permute (ord f) (q (Labels.faceInTree x mask f))) b)
        (corner (permute (ord f) (q (Labels.faceInTree x mask f))) a))
        (sub (U (Labels.faceInTree x mask f) ((ord f).index b))
          (U (Labels.faceInTree x mask f) ((ord f).index a)))=
      (Ext.refH o (SourceFlat.label (srcN x) f b)-Ext.refH o (SourceFlat.label (srcN x) f a))*
      (Ext.refH o (SourceFlat.label (srcN x) f b)-Ext.refH o (SourceFlat.label (srcN x) f a)) := by
    intro a b
    have h := hU _ (TheoremT.full_face_tree_lt x src hx mask hr f (by unfold Ext.nFaces; omega))
      ((ord f).index a) ((ord f).index b)
    simp only [Rat.zero_mul,Rat.add_zero,Labels.recordHeight,hord f hff] at h
    simpa only [corner_permute,Ext.refH] using h
  have h := normalized_face_strain s t _ _ (hplace f hff) _ _ hs k l
  simpa only [sourceFrameField,Rat.zero_mul,Rat.add_zero] using h

theorem source_order_field_glue (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) U)
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (s t : Triangle Rat) (i k : Nat) (hi : i<srcN x) (hk : k<3)
    (hb : mask.getD (srcPos (srcN x) (3*i+k)) false=true)
    (a b c d : Fin 3)
    (ha : SourceFlat.label (srcN x) (patchEnds (srcN x) i k).1 a=(srcEdge (3*i+k)).1)
    (hb' : SourceFlat.label (srcN x) (patchEnds (srcN x) i k).1 b=(srcEdge (3*i+k)).2)
    (hc : SourceFlat.label (srcN x) (patchEnds (srcN x) i k).2 c=(srcEdge (3*i+k)).1)
    (hd : SourceFlat.label (srcN x) (patchEnds (srcN x) i k).2 d=(srcEdge (3*i+k)).2) :
    sourceFrameField s t x mask ord U (patchEnds (srcN x) i k).1 a=
      sourceFrameField s t x mask ord U (patchEnds (srcN x) i k).2 c ∧
    sourceFrameField s t x mask ord U (patchEnds (srcN x) i k).1 b=
      sourceFrameField s t x mask ord U (patchEnds (srcN x) i k).2 d := by
  obtain ⟨_,hf,hg,_⟩ := label_incidence (srcN x) i k hi hk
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
  have hgl := retained_route_label_glue (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
    (Labels.labelOfData (Labels.data x)) U hU
    (actual_record_labels_injective x src hx mask hr) _ he hb _ _ hfaces _ _ _ _ hla hlb hlc hld
  exact ⟨congrArg (pullVector s t) hgl.1,congrArg (pullVector s t) hgl.2⟩

#print axioms source_order_field_strain
#print axioms source_order_field_glue
end
end ConvexUnfolding.SectionJ.Development
