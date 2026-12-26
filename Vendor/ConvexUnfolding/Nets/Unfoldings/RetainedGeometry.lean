module

public import ConvexUnfolding.Nets.Unfoldings.GraphRigidity

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Original-face geometry of the actual retained checker hinges

The traversal's inverse transports
both gluing and opposite hinge sides back to the actual mesh. No acceptance
or pairwise disjointness hypothesis is used.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
  ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI.TheoremT

theorem corresponds_opposite (e : Edge) (p v : Visit) (hc : Corresponds e p v)
    (h0 : e.left0≠e.right0) (h1 : e.left1≠e.right1) (q : Nat → Triangle Rat)
    (hglue : corner (q e.face0) e.left0=corner (q e.face1) e.left1 ∧
      corner (q e.face0) e.right0=corner (q e.face1) e.right1) :
    Opposite (permute v.order (q v.source)).a (permute v.order (q v.source)).b
      (corner (permute p.order (q p.source)) (remaining v.left v.right))
      (permute v.order (q v.source)).c ↔
    Opposite (corner (q e.face0) e.left0) (corner (q e.face0) e.right0)
      (corner (q e.face0) (remaining e.left0 e.right0))
      (corner (q e.face1) (remaining e.left1 e.right1)) := by
  rcases hc with ⟨hp,hv,hpa,hpb,hva,hvb⟩ | ⟨hp,hv,hpa,hpb,hva,hvb⟩
  · have hlr : v.left≠v.right := by intro hz; exact h0 (hpa.symm.trans ((congrArg _ hz).trans hpb))
    rw [corner_permute,index_remaining _ _ _ hlr,hpa,hpb]
    change Opposite (corner (q v.source) v.order.first) (corner (q v.source) v.order.second)
      (corner (q p.source) (remaining e.left0 e.right0)) (corner (q v.source) v.order.third) ↔ _
    rw [third_remaining,hva,hvb,← hp,← hv,← hglue.1,← hglue.2]
  · have hlr : v.left≠v.right := by intro hz; exact h1 (hpa.symm.trans ((congrArg _ hz).trans hpb))
    rw [corner_permute,index_remaining _ _ _ hlr,hpa,hpb]
    change Opposite (corner (q v.source) v.order.first) (corner (q v.source) v.order.second)
      (corner (q p.source) (remaining e.left1 e.right1)) (corner (q v.source) v.order.third) ↔ _
    rw [third_remaining,hva,hvb,← hp,← hv]
    constructor <;> intro h <;> exact opposite_symm _ _ _ _ h

theorem mask_opposite_iff_tree (m : Mesh) (mask : List Bool) (r : List Visit)
    (hm : MeshValid m) (hr : RouteValid m mask r) (q : Nat → Triangle Rat)
    (hg : MaskGlued m mask q) :
    MaskOpposite m mask q ↔ HingeOpposite (records m r).length
      (DeterministicTreeChecker.parent (records m r))
      (DeterministicTreeChecker.left (records m r))
      (DeterministicTreeChecker.right (records m r)) (orderedLayout r q) := by
  obtain ⟨_,_,_,_,_,_,_,_,hlink,hcover⟩ := hr
  have step : ∀ i, ∀ (_ : 0<i) (_ : i<r.length),
      Opposite (orderedLayout r q i).a (orderedLayout r q i).b
        (corner (orderedLayout r q (DeterministicTreeChecker.parent (records m r) i))
          (remaining (DeterministicTreeChecker.left (records m r) i)
            (DeterministicTreeChecker.right (records m r) i))) (orderedLayout r q i).c ↔
      Opposite (corner (q (edgeAt m (visitAt r i).edge).face0) (edgeAt m (visitAt r i).edge).left0)
        (corner (q (edgeAt m (visitAt r i).edge).face0) (edgeAt m (visitAt r i).edge).right0)
        (corner (q (edgeAt m (visitAt r i).edge).face0)
          (remaining (edgeAt m (visitAt r i).edge).left0 (edgeAt m (visitAt r i).edge).right0))
        (corner (q (edgeAt m (visitAt r i).edge).face1)
          (remaining (edgeAt m (visitAt r i).edge).left1 (edgeAt m (visitAt r i).edge).right1)) := by
    intro i hi0 hi
    obtain ⟨hp,he,hb,hc⟩ := hlink i hi0 hi
    have hev := hm.2.2 _ he
    rw [parent_record m r i hi,left_record m r i hi,right_record m r i hi]
    exact corresponds_opposite _ _ _ hc hev.2.2.2.1 hev.2.2.2.2.1 q (hg _ he hb)
  constructor
  · intro ho i hi0 hi
    have hil : i<r.length := by simpa using hi
    obtain ⟨_,he,hb,_⟩ := hlink i hi0 hil
    exact (step i hi0 hil).mpr (ho _ he hb)
  · intro ho e he hb
    obtain ⟨i,hi0,hi,hie⟩ := hcover e he hb
    have hs := (step i hi0 hi).mp (ho i hi0 (by simpa using hi))
    simpa only [hie] using hs

/-- The inverse traversal preserves all actual retained hinge sides. -/
theorem original_tree_geometry (m : Mesh) (mask : List Bool) (r : List Visit)
    (hm : MeshValid m) (hr : RouteValid m mask r) (q : Nat → Triangle Rat)
    (ht : TreeGlued (records m r).length (DeterministicTreeChecker.parent (records m r))
      (DeterministicTreeChecker.left (records m r))
      (DeterministicTreeChecker.right (records m r)) q)
    (ho : HingeOpposite (records m r).length (DeterministicTreeChecker.parent (records m r))
      (DeterministicTreeChecker.left (records m r))
      (DeterministicTreeChecker.right (records m r)) q) :
    MaskGlued m mask (originalLayout r q) ∧ MaskOpposite m mask (originalLayout r q) := by
  have ht' : TreeGlued (records m r).length (DeterministicTreeChecker.parent (records m r))
      (DeterministicTreeChecker.left (records m r))
      (DeterministicTreeChecker.right (records m r)) (orderedLayout r (originalLayout r q)) := by
    intro i hi0 hi
    obtain ⟨hp,ha,hb⟩ := ht i hi0 hi
    have hil : i<r.length := by simpa using hi
    have hpl : DeterministicTreeChecker.parent (records m r) i<r.length := by omega
    rw [ordered_original m mask r hr q i hil,ordered_original m mask r hr q _ hpl]
    exact ⟨hp,ha,hb⟩
  have hg := (maskGlued_iff_tree m mask r hr _).mpr ht'
  refine ⟨hg,(mask_opposite_iff_tree m mask r hm hr _ hg).mpr ?_⟩
  intro i hi0 hi
  have hil : i<r.length := by simpa using hi
  have hp := (ht i hi0 hi).1
  have hpl : DeterministicTreeChecker.parent (records m r) i<r.length := by omega
  rw [ordered_original m mask r hr q i hil,ordered_original m mask r hr q _ hpl]
  exact ho i hi0 hi

#print axioms original_tree_geometry
end ConvexUnfolding.SectionJ.Development
