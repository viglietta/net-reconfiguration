module

public import ConvexUnfolding.Nets.TheoremT.Overlap
public import ConvexUnfolding.Nets.Strong.HingeContact
public import ConvexUnfolding.Nets.Guards.HubWitness

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Accepted checkers supply opposite-sided unfoldings

The checker's geometric witness already has
the required hinge opposition, because nondegenerate triangles with disjoint
interiors lie on opposite sides of their common hinge. This discharges H1's
accepted-mask existence premise for every mesh family. It does not provide
the reference layout, first-order field, quantitative estimates, or hub rows.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.TheoremT

/-- An accepted tree checker's actual candidate is an unfolding in Theorem T's sense. -/
theorem candidate_unfolding_of_check (input : DeterministicTreeChecker.Input)
    (hc : DeterministicTreeChecker.check input = true) :
    Unfolding input (DeterministicTreeChecker.candidate input) := by
  obtain ⟨hv, ht, hd, hl⟩ := (DeterministicTreeChecker.check_decompose input).mp hc
  obtain ⟨hn, hdis⟩ := (checkLayout_correct _ _).mp hl
  refine ⟨ht, hd, hingeOpposite_of_disjoint _ _ _ _ _ ht ?_ hn hdis⟩
  intro i hi0 hi
  exact (hv.2.2 i hi0 hi).2.1

/-- Every retained hinge of a disjoint valid mesh development has opposite tips. -/
theorem mask_opposite_of_disjoint (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (q : Nat → Triangle Rat) (hg : MaskGlued m mask q)
    (hd : ∀ f, f < m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hdis : PairwiseDisjoint m.faces.length q) : MaskOpposite m mask q := by
  intro ei hei hkeep
  obtain ⟨hf0, hf1, hne, hlr0, hlr1, _, _⟩ := hm.2.2 ei hei
  obtain ⟨ha, hb⟩ := hg ei hei hkeep
  have hn0 := hingeView_nondegenerate (q (edgeAt m ei).face0)
    (edgeAt m ei).left0 (edgeAt m ei).right0 hlr0
    (Strong.HingeContact.develop_nondegenerate m hm _ _ hf0 (hd _ hf0))
  have hn1 := hingeView_nondegenerate (q (edgeAt m ei).face1)
    (edgeAt m ei).left1 (edgeAt m ei).right1 hlr1
    (Strong.HingeContact.develop_nondegenerate m hm _ _ hf1 (hd _ hf1))
  have hviews : InteriorsDisjoint
      (hingeView (q (edgeAt m ei).face0) (edgeAt m ei).left0 (edgeAt m ei).right0)
      (hingeView (q (edgeAt m ei).face1) (edgeAt m ei).left1 (edgeAt m ei).right1) := by
    intro p ⟨h0, h1⟩
    exact hdis _ _ hf0 hf1 hne p
      ⟨(hingeView_interior _ _ _ hlr0 p).mp h0,
       (hingeView_interior _ _ _ hlr1 p).mp h1⟩
  apply disjoint_shared_edge_opposite
  · exact hn0
  · simpa only [Nondegenerate, hingeView, ha, hb] using hn1
  · simpa only [hingeView, ha, hb] using hviews

/-- Acceptance alone supplies a rational unfolding of the original labelled mesh. -/
theorem mask_unfolding_exists_of_check (m : Mesh) (mask : List Bool)
    (hc : MaskAdapter.check m mask = true) :
    ∃ q : Nat → Triangle Rat, MaskUnfolding m mask q := by
  obtain ⟨hm, _, q, hg, hd, hdis⟩ := (MaskAdapter.check_correct (K := Rat) m mask).mp hc
  exact ⟨q, hg, hd, mask_opposite_of_disjoint m mask hm q hg hd hdis⟩

/-- H1's accepted-mask existence specification holds for every mesh family. -/
theorem accepted_unfold_spec (meshOf : List Bool → Mesh) (Acc : List Bool → Prop) :
    H1Cert.Hub.UnfoldSpec meshOf Acc := by
  intro x _ mask hc
  exact mask_unfolding_exists_of_check (meshOf x) mask hc

end ConvexUnfolding.SectionJ.Development

#print axioms ConvexUnfolding.SectionJ.Development.candidate_unfolding_of_check
#print axioms ConvexUnfolding.SectionJ.Development.mask_opposite_of_disjoint
#print axioms ConvexUnfolding.SectionJ.Development.mask_unfolding_exists_of_check
#print axioms ConvexUnfolding.SectionJ.Development.accepted_unfold_spec
