module

public import ConvexUnfolding.Nets.Unfoldings.RetainedGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One rigid placement for a connected retained submesh

The selected edges are actual mesh
indices; their geometry comes from the original checker traversal.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
  ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI.TheoremT

def retainedSubgraph (m : Mesh) (mask : List Bool) (E : Nat → Prop) (i j : Nat) : Prop :=
  ∃ e, e<m.edges.length ∧ mask.getD e false=true ∧ E e ∧
    (((edgeAt m e).face0=i ∧ (edgeAt m e).face1=j) ∨
     ((edgeAt m e).face0=j ∧ (edgeAt m e).face1=i))

/-- The only flat-side premise is on the selected reference hinges. -/
theorem mask_component_normalize (m : Mesh) (mask : List Bool) (E : Nat → Prop)
    (q r : Nat → Triangle Rat) (root : Nat) (hm : MeshValid m)
    (hroot : root<m.faces.length) (hr : Nondegenerate (r root))
    (hmetric : ∀ i, i<m.faces.length → ∀ k l : Fin 3,
      sq (sub (corner (q i) l) (corner (q i) k))=
        sq (sub (corner (r i) l) (corner (r i) k)))
    (hqg : MaskGlued m mask q) (hrg : MaskGlued m mask r)
    (hqo : MaskOpposite m mask q)
    (hro : ∀ e, e<m.edges.length → mask.getD e false=true → E e →
      Opposite (corner (r (edgeAt m e).face0) (edgeAt m e).left0)
        (corner (r (edgeAt m e).face0) (edgeAt m e).right0)
        (corner (r (edgeAt m e).face0) (remaining (edgeAt m e).left0 (edgeAt m e).right0))
        (corner (r (edgeAt m e).face1) (remaining (edgeAt m e).left1 (edgeAt m e).right1))) :
    ∀ j, Reach (retainedSubgraph m mask E) root j →
      q j=mapTriangle (normalize (r root) (q root)) (r j) := by
  apply hinge_graph_normalize m.faces.length _ q r root hroot hr hmetric
  intro i j hij
  obtain ⟨e,he,hb,hs,hij⟩ := hij
  have hv := hm.2.2 e he
  have hq := hqg e he hb
  have hr' := hrg e he hb
  have hq' := hqo e he hb
  have ho := hro e he hb hs
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨hv.2.1,(edgeAt m e).left0,(edgeAt m e).right0,
      (edgeAt m e).left1,(edgeAt m e).right1,hv.2.2.2.2.1,hq.1,hq.2,hr'.1,hr'.2,?_,?_⟩
    · simpa only [← hq.1,← hq.2] using hq'
    · simpa only [← hr'.1,← hr'.2] using ho
  · refine ⟨hv.1,(edgeAt m e).left1,(edgeAt m e).right1,
      (edgeAt m e).left0,(edgeAt m e).right0,hv.2.2.2.1,hq.1.symm,hq.2.symm,
      hr'.1.symm,hr'.2.symm,opposite_symm _ _ _ _ hq',opposite_symm _ _ _ _ ho⟩

#print axioms mask_component_normalize
end ConvexUnfolding.SectionJ.Development
