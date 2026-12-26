module

public import ConvexUnfolding.Nets.Unfoldings.RetainedGeometry
public import ConvexUnfolding.Nets.Strong.StrongRestrict
public import ConvexUnfolding.Nets.Fibers.FwdB2
public import ConvexUnfolding.Nets.Fibers.Retain

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Weak disjointness from an accepted assembly view before full acceptance

Restrict a full opposite-sided unfolding to the retained edges of one
literal X2 view. Its own checker acceptance transfers disjointness to the
two faces in the original record layout, even if another pair overlaps.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.AssemblyView

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract
open Restrict (ViewMatches view_faces_length view_faceAt view_edge)

/-- Restrict opposite sides, the physical metrics, and gluing simultaneously. -/
theorem unfolding_on_assembly (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hA : ∀ a∈A, a<m.faces.length) (hvm : ViewMatches m M A R)
    (q : Nat → Triangle Rat) (hu : MaskUnfolding m M q) :
    MaskUnfolding (viewMeshA m A R).1 (viewMeshA m A R).2 (fun i => q (A.getD i 0)) := by
  have hidx (a : Nat) (ha : a∈A) : A.getD (A.idxOf a) 0=a := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha)]
    exact List.getElem_idxOf _
  have edge (k : Nat) (hk : k<(viewMeshA m A R).1.edges.length)
      (hb : (viewMeshA m A R).2.getD k false=true) :
      ∃ ei, ei<m.edges.length ∧ M.getD ei false=true ∧
        edgeAt (viewMeshA m A R).1 k=reindex A (edgeAt m ei) ∧
        (edgeAt m ei).face0∈A ∧ (edgeAt m ei).face1∈A := by
    obtain ⟨ei,hei,hin,hek,hbit⟩ := view_edge m A R k hk
    rw [hbit,hvm ei hei hin] at hb
    simp only [edgeInA,Bool.and_eq_true,List.contains_iff_mem] at hin
    exact ⟨ei,hei,hb,hek,hin⟩
  refine ⟨?_,?_,?_⟩
  · intro k hk hb
    obtain ⟨ei,hei,hbit,he,h0,h1⟩ := edge k hk hb
    simp only [he,reindex,hidx _ h0,hidx _ h1]
    exact hu.1 ei hei hbit
  · intro i hi
    rw [view_faces_length] at hi
    rw [view_faceAt m A R i hi]
    apply hu.2.1
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact hA _ (List.getElem_mem hi)
  · intro k hk hb
    obtain ⟨ei,hei,hbit,he,h0,h1⟩ := edge k hk hb
    simp only [he,reindex,hidx _ h0,hidx _ h1]
    exact hu.2.2 ei hei hbit

/-- Return an arbitrary opposite-sided record unfolding to original
mesh coordinates, before the full non-overlap check. -/
theorem original_mask_unfolding (m : Mesh) (M : List Bool) (hm : MeshValid m)
    (hr : RouteValid m M (traversal m M)) (X0 : Nat → Triangle Rat)
    (hu : Unfolding (CT.trIn m M) X0) :
    MaskUnfolding m M (originalLayout (traversal m M) X0) := by
  let r := traversal m M
  let q := originalLayout r X0
  obtain ⟨hglue,hopp⟩ := Development.original_tree_geometry m M r hm hr X0 hu.1 hu.2.2
  refine ⟨hglue,?_,hopp⟩
  intro f hf
  obtain ⟨hi,hs⟩ := hr.2.2.2.2.2.2.2.1 f hf
  have h := hu.2.1 (sourceToOrder r f) (by simpa [r,CT.trIn] using hi)
  change Develops _ (DeterministicTreeChecker.face (records m r) _) at h
  rw [face_record m r _ hi,hs] at h
  simpa only [q,originalLayout,r,spatial_inverse] using
    develops_permute (visitAt r (sourceToOrder r f)).order.inverse _ _ h

/-- An accepted matching assembly enforces weak separation on every pair of its
faces in any unfolding of the full checker record tree. -/
theorem records_of_accepted_assembly (m : Mesh) (M : List Bool) (hm : MeshValid m)
    (hr : RouteValid m M (traversal m M)) (A : List Nat) (R : List (Nat × Nat))
    (hA : ∀ a∈A, a<m.faces.length) (hvm : ViewMatches m M A R)
    (hc : MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2=true)
    (X0 : Nat → Triangle Rat) (hu : Unfolding (CT.trIn m M) X0)
    (i j : Nat) (hi : i<CT.trF m M) (hj : j<CT.trF m M) (hij : i≠j)
    (hf : FwdB2.mfOf m M i∈A) (hg : FwdB2.mfOf m M j∈A) :
    InteriorsDisjoint (X0 i) (X0 j) := by
  let r := traversal m M
  let q := originalLayout r X0
  have hir : i<r.length := by simpa [r,CT.trF,CT.trIn] using hi
  have hjr : j<r.length := by simpa [r,CT.trF,CT.trIn] using hj
  have hup := original_mask_unfolding m M hm hr X0 hu
  have hdis := mask_disjoint_of_check _ _ hc _ (unfolding_on_assembly m M A R hA hvm q hup)
  let f := FwdB2.mfOf m M i
  let g := FwdB2.mfOf m M j
  have idx (a : Nat) (ha : a∈A) : A.getD (A.idxOf a) 0=a := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha)]
    exact List.getElem_idxOf _
  have hfg : f≠g := fun h => hij (route_source_injective m M r hr i j hir hjr h)
  have hd := hdis (A.idxOf f) (A.idxOf g)
    (by rw [view_faces_length]; exact List.idxOf_lt_length_of_mem hf)
    (by rw [view_faces_length]; exact List.idxOf_lt_length_of_mem hg)
    (fun h => hfg ((idx f hf).symm.trans ((congrArg (fun k => A.getD k 0) h).trans (idx g hg))))
  change InteriorsDisjoint (q (A.getD (A.idxOf f) 0)) (q (A.getD (A.idxOf g) 0)) at hd
  rw [idx f hf,idx g hg] at hd
  have hrec : InteriorsDisjoint (orderedLayout r q i) (orderedLayout r q j) :=
    (disjoint_permute _ _ _ _).mpr hd
  simpa only [q,ordered_original m M r hr X0 i hir,ordered_original m M r hr X0 j hjr] using hrec

end ConvexUnfolding.SectionJ.AssemblyView

#print axioms ConvexUnfolding.SectionJ.AssemblyView.records_of_accepted_assembly
