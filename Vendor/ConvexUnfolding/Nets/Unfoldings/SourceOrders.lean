module

public import ConvexUnfolding.Nets.Unfoldings.SourceRecordEdges
public import ConvexUnfolding.Nets.TheoremT.ReferenceFaces

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-face corner orders and the literal source metric
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SectionJ.Fib
  ConvexUnfolding.RationalTreeDevelopment
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI
  ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

theorem source_record_orders (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask)) :
    ∃ ord : Nat → Order, ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k := by
  have hp : ∀ f, ∃ p : Order, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) (p.index k)=
        SourceFlat.label (srcN x) f k := by
    intro f
    by_cases hf : f≤2*srcN x
    · obtain ⟨p,hp⟩ := TheoremT.full_face_record_order x src hx mask hr f
        (by unfold Ext.nFaces; omega)
      refine ⟨p.inverse,fun _ k => ?_⟩
      rw [hp,CanB.FF_src _ _ hf,inverse_index]
      rfl
    · exact ⟨.abc,fun h => False.elim (hf h)⟩
  exact ⟨fun f => Classical.choose (hp f),fun f => Classical.choose_spec (hp f)⟩

theorem source_order_metric (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (q : Nat → Triangle Rat)
    (hq : RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (f : Nat) (hf : f≤2*srcN x) (k l : Fin 3) :
    sq (sub (corner (permute (ord f) (q (Labels.faceInTree x mask f))) l)
      (corner (permute (ord f) (q (Labels.faceInTree x mask f))) k))=
    sq (sub (corner (SourceFlat.face (srcN x) (Ext.refP o) f) l)
      (corner (SourceFlat.face (srcN x) (Ext.refP o) f) k)) := by
  rw [corner_permute,corner_permute,
    hq.2.1 _ (TheoremT.full_face_tree_lt x src hx mask hr f (by unfold Ext.nFaces; omega))]
  change sq (sub (Ext.refP o (Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index l)))
    (Ext.refP o (Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k))))=_
  rw [hord f hf l,hord f hf k,SourceFlat.corner_face,SourceFlat.corner_face]

#print axioms source_record_orders
#print axioms source_order_metric
end
end ConvexUnfolding.SectionJ.Development
