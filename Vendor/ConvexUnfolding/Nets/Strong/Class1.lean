module

public import ConvexUnfolding.Nets.Strong.NGForward

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Class-1 pairs of the forward mask from NG (prose Lemma 3.2 "if", view level)

Module `ConvexUnfolding.Nets.Strong.Class1`,
namespace `ConvexUnfolding.SectionI.Strong.Class1`.

The design notes Lemma 3.2 ("if", for the non-glued and glued class-1 pairs together): if an
assembly view passes NG, every pair of faces of that assembly meets, in the development of the
full mask, only inside its glued part. This direction needs neither Lemma 1.12 nor any polytope
hypothesis: view gluing is contained in full gluing (`full_of_view_identified`).

Proved:

* `full_of_view_identified`: identification in EXT's view (mask `isRetA R`) implies identification
  in the full mesh under `M`, when `ViewMatches m M A R`;
* `view_glue_le`: the view's union-find glue mask is below the full one;
* `restrict_dev`: the restriction `i ↦ q (A.getD i 0)` of a full development is a development of
  the view (hinges glued, physical metrics, disjoint interiors);
* **`class1_contact`**: if the full mask is weakly accepted under `M`, the view is weakly accepted
  and passes NG (`Exterior.ngView m A R = true`), `A` is duplicate-free and inside the mesh, and
  `ViewMatches m M A R`, then for **every** full development `q` and all `i ≠ j < |A|`,
  `ContactGlued (q A[i]) (q A[j]) (meshGlueB m M A[i] A[j])`: the class-1 part of the
  `StrongForwardSpec` contact condition, in the original numbering.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.Class1

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.Strong.Restrict
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA edgeInA isRetA reindex)

theorem full_of_view_identified (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hvm : ViewMatches m M A R) {u w : Nat × Nat}
    (h : MeshIdentified (viewMeshA m A R).1 (viewMeshA m A R).2 u w) :
    MeshIdentified m M (A.getD u.1 0, u.2) (A.getD w.1 0, w.2) := by
  have hidx : ∀ x, x∈A → A.getD (A.idxOf x) 0=x := fun x hx => by
    rw [getD_lt A _ (List.idxOf_lt_length_of_mem hx)]; exact List.getElem_idxOf _
  induction h with
  | refl c => exact MeshIdentified.refl _
  | left k hk hb =>
    obtain ⟨ei, hei, hin, hek, hmk⟩ := view_edge m A R k hk
    rw [hmk, hvm ei hei hin] at hb
    simp only [edgeInA, Bool.and_eq_true, List.contains_iff_mem] at hin
    rw [hek]
    show MeshIdentified m M (A.getD (A.idxOf (edgeAt m ei).face0) 0, (edgeAt m ei).left0.val)
      (A.getD (A.idxOf (edgeAt m ei).face1) 0, (edgeAt m ei).left1.val)
    rw [hidx _ hin.1, hidx _ hin.2]
    exact MeshIdentified.left ei hei hb
  | right k hk hb =>
    obtain ⟨ei, hei, hin, hek, hmk⟩ := view_edge m A R k hk
    rw [hmk, hvm ei hei hin] at hb
    simp only [edgeInA, Bool.and_eq_true, List.contains_iff_mem] at hin
    rw [hek]
    show MeshIdentified m M (A.getD (A.idxOf (edgeAt m ei).face0) 0, (edgeAt m ei).right0.val)
      (A.getD (A.idxOf (edgeAt m ei).face1) 0, (edgeAt m ei).right1.val)
    rw [hidx _ hin.1, hidx _ hin.2]
    exact MeshIdentified.right ei hei hb
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem view_glue_le (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hm : MeshValid m) (hmv : MeshValid (viewMeshA m A R).1) (hvm : ViewMatches m M A R)
    (hA : ∀ a, a∈A → a<m.faces.length) (i j c : Nat) (hi : i<A.length) (hj : j<A.length) (hc : c<3)
    (h : meshGlueB (viewMeshA m A R).1 (viewMeshA m A R).2 i j c=true) :
    meshGlueB m M (A.getD i 0) (A.getD j 0) c=true := by
  have hvl := view_faces_length m A R
  rw [GluedPart.meshGlueB_iff _ _ hmv i j c (by rw [hvl]; exact hi) (by rw [hvl]; exact hj) hc] at h
  obtain ⟨d, hd, hid⟩ := h
  have hAi : ∀ i, i<A.length → A.getD i 0<m.faces.length := fun i hi => by
    rw [getD_lt A i hi]; exact hA _ (List.getElem_mem hi)
  rw [GluedPart.meshGlueB_iff m M hm _ _ c (hAi i hi) (hAi j hj) hc]
  exact ⟨d, hd, full_of_view_identified m M A R hvm hid⟩

/-- The restriction of a full development is a development of the view. -/
theorem restrict_dev (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hnd : A.Nodup) (hA : ∀ a, a∈A → a<m.faces.length) (hvm : ViewMatches m M A R)
    (q : Nat → Triangle Rat) (hg : MaskGlued m M q)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hpd : PairwiseDisjoint m.faces.length q) :
    MaskGlued (viewMeshA m A R).1 (viewMeshA m A R).2 (fun i => q (A.getD i 0)) ∧
    (∀ i, i<(viewMeshA m A R).1.faces.length →
      Develops (q (A.getD i 0)) (faceAt (viewMeshA m A R).1 i).triangle) ∧
    PairwiseDisjoint (viewMeshA m A R).1.faces.length (fun i => q (A.getD i 0)) := by
  have hvl := view_faces_length m A R
  have hAi : ∀ i, i<A.length → A.getD i 0<m.faces.length := fun i hi => by
    rw [getD_lt A i hi]; exact hA _ (List.getElem_mem hi)
  have hidx : ∀ x, x∈A → A.getD (A.idxOf x) 0=x := fun x hx => by
    rw [getD_lt A _ (List.idxOf_lt_length_of_mem hx)]; exact List.getElem_idxOf _
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hmk
    obtain ⟨ei, hei, hin, hek, hmk'⟩ := view_edge m A R k hk
    rw [hmk', hvm ei hei hin] at hmk
    have hge := hg ei hei hmk
    simp only [edgeInA, Bool.and_eq_true, List.contains_iff_mem] at hin
    show corner (q (A.getD (edgeAt (viewMeshA m A R).1 k).face0 0)) (edgeAt (viewMeshA m A R).1 k).left0=
        corner (q (A.getD (edgeAt (viewMeshA m A R).1 k).face1 0)) (edgeAt (viewMeshA m A R).1 k).left1 ∧
      corner (q (A.getD (edgeAt (viewMeshA m A R).1 k).face0 0)) (edgeAt (viewMeshA m A R).1 k).right0=
        corner (q (A.getD (edgeAt (viewMeshA m A R).1 k).face1 0)) (edgeAt (viewMeshA m A R).1 k).right1
    rw [hek]
    show corner (q (A.getD (A.idxOf (edgeAt m ei).face0) 0)) (edgeAt m ei).left0=
        corner (q (A.getD (A.idxOf (edgeAt m ei).face1) 0)) (edgeAt m ei).left1 ∧
      corner (q (A.getD (A.idxOf (edgeAt m ei).face0) 0)) (edgeAt m ei).right0=
        corner (q (A.getD (A.idxOf (edgeAt m ei).face1) 0)) (edgeAt m ei).right1
    rw [hidx _ hin.1, hidx _ hin.2]
    exact hge
  · intro i hi
    rw [hvl] at hi
    rw [view_faceAt m A R i hi]
    exact hd _ (hAi i hi)
  · intro i j hi hj hij
    rw [hvl] at hi hj
    apply hpd _ _ (hAi i hi) (hAi j hj)
    rw [getD_lt A i hi, getD_lt A j hj]
    intro he
    exact hij (List.Nodup.eq_of_getElem_eq hnd hi hj he)

/-- **Class-1 contact from NG** (prose Lemma 3.2 "if"): every full development meets the
glued-part condition on the pairs of faces of an assembly whose view passes NG. -/
theorem class1_contact (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hw : MaskAdapter.check m M=true)
    (hwv : MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2=true)
    (hng : Exterior.ngView m A R=true)
    (hnd : A.Nodup) (hA : ∀ a, a∈A → a<m.faces.length) (hvm : ViewMatches m M A R)
    (q : Nat → Triangle Rat) (hg : MaskGlued m M q)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hpd : PairwiseDisjoint m.faces.length q) :
    ∀ i j, i<A.length → j<A.length → i≠j →
      ContactGlued (q (A.getD i 0)) (q (A.getD j 0)) (fun c => meshGlueB m M (A.getD i 0) (A.getD j 0) c.val) := by
  obtain ⟨hm, _, _⟩ := (check_correct (K:=Rat) m M).mp hw
  obtain ⟨hmv, _, _⟩ := (check_correct (K:=Rat) _ _).mp hwv
  have hvs : StrongTarget.check (viewMeshA m A R).1 (viewMeshA m A R).2=true := by
    rw [StrongTarget.check_eq, hwv, Bool.true_and]
    exact hng
  obtain ⟨hg', hd', hpd'⟩ := restrict_dev m M A R hnd hA hvm q hg hd hpd
  have hvl := view_faces_length m A R
  intro i j hi hj hij x hx1 hx2
  have hc := contact_of_strong _ _ hvs (fun i => q (A.getD i 0)) hg' hd' hpd' i j
    (by rw [hvl]; exact hi) (by rw [hvl]; exact hj) hij x hx1 hx2
  exact inHull_mono _ _ _ (fun k hk => view_glue_le m M A R hm hmv hvm hA i j k.val hi hj k.isLt hk) x hc

end ConvexUnfolding.SectionI.Strong.Class1
