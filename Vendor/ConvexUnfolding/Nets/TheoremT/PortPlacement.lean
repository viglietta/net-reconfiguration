module

public import ConvexUnfolding.Nets.TheoremT.PortHinges
public import ConvexUnfolding.Nets.Unfoldings.FieldPullback

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One source frame places all three exterior roots
The source order may be the same witness returned by the exact source-port
phase theorem. No fresh gauge or independent unfolding is introduced.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

theorem source_placement_for_orders (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k) :
    ∀ f, f≤2*srcN x → permute (ord f) (q (Labels.faceInTree x mask f))=
      mapTriangle (normalize (SourceFlat.face (srcN x) (refP o) 0)
        (permute (ord 0) (q (Labels.faceInTree x mask 0))))
        (SourceFlat.face (srcN x) (refP o) f) := by
  obtain ⟨ord',hord',hplace⟩ := source_patch_placement x src hx mask hr o href q hq hpatch
  have ho : ∀ f, f≤2*srcN x → ∀ k : Fin 3, (ord f).index k=(ord' f).index k := by
    intro f hf k
    apply three_labels_injective _ (Labels.record_labels_distinct x src hx mask hr _
      (full_face_tree_lt x src hx mask hr f (by unfold nFaces; omega)))
    exact (hord f hf k).trans (hord' f hf k).symm
  have hp : ∀ f, f≤2*srcN x → permute (ord f) (q (Labels.faceInTree x mask f))=
      permute (ord' f) (q (Labels.faceInTree x mask f)) := by
    intro f hf
    apply triangle_eq_of_hinge_corners _ _ 0 1 (by decide)
    all_goals rw [corner_permute,corner_permute,ho f hf]
  intro f hf
  rw [hp f hf,hp 0 (by omega)]
  exact hplace f hf

/-- All three actual exterior root triangles use the source's one rigid frame. -/
theorem port_placement (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (ordS ordE : Nat → Order)
    (hS : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
        SourceFlat.label (srcN x) f k)
    (hE : ∀ f, f<1797 → ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ordE f).index k)=
        Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : decode (srcN x) e=true)
    (i : Nat) (hi : i<3) :
    permute (ordE (bridgeFace i)) (q (exteriorTreeFace x mask (bridgeFace i)))=
      mapTriangle (normalize (SourceFlat.face (srcN x) (refP o) 0)
        (permute (ordS 0) (q (Labels.faceInTree x mask 0))))
        (nominalLayout (refP o) (srcN x) e (bridgeFace i)) := by
  let s := SourceFlat.face (srcN x) (refP o) 0
  let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
  have hnd : Nondegenerate s := by
    have hp := SourceFlat.reference_source_positive coeffHeight x src hx o href 0 (by omega)
    change orient s.a s.b s.c≠0
    exact Rat.ne_of_gt hp
  have hgram : RootGram s t := rootGram_of_corner_metrics t s
    (source_order_metric x src hx mask hr o q hq ordS hS 0 (by omega))
  have hs := source_placement_for_orders x src hx mask hr o href q hq hpatch ordS hS
  have hf := (source_port_labels (srcN x) (Val.srcN_pos x src hx) i hi).1
  have hg : bridgeFace i<1797 := Nat.lt_trans (port_faces_upper i hi) (by decide)
  obtain ⟨a,b,c,d,hab,hcd,hqa,hqb,hpa,hpb,hqo,hpo⟩ :=
    port_order_hinges x src hx mask hr o href q hq ordS ordE hS hE e hd i hi
      (actual_port_bit (srcN x) (Val.srcN_pos x src hx) mask e he hd i hi)
  change permute (ordE (bridgeFace i)) (q (exteriorTreeFace x mask (bridgeFace i)))=
    mapTriangle (normalize s t) (nominalLayout (refP o) (srcN x) e (bridgeFace i))
  refine placed_triangle_unique _ _ c d hcd ?_ ?_ ?_
    (corner (permute (ordS (portFace (srcN x) i))
      (q (Labels.faceInTree x mask (portFace (srcN x) i)))) (remaining a b)) ?_ ?_
  · rw [← hqa,hs _ hf,corner_map,corner_map,hpa]
  · rw [← hqb,hs _ hf,corner_map,corner_map,hpb]
  · intro k l
    rw [corner_map,corner_map,normalize_squared_distance s t hnd hgram]
    exact exterior_order_metric x src hx mask hr o href q hq ordE hE e _ hg k l
  · simpa only [hqa,hqb] using hqo
  · rw [hs _ hf]
    simpa only [corner_map,hpa,hpb] using normalize_opposite s t hnd hgram _ _ _ _ hpo

#print axioms source_placement_for_orders
#print axioms port_placement
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
