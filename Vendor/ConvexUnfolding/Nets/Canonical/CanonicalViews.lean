module

public import ConvexUnfolding.Nets.Canonical.ViewFacets

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Concrete canonical view inputs and their bounds

Each canonical part is an injective relabelling of one of the two fixed local
components. Its actual sorted face list lies in the physical body and has at
most 1800 entries. The actual view validity and fixed-output facet bridge
therefore need no additional combinatorial premises for these components.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment

noncomputable section

abbrev canonicalA (x : W) (part : List Nat) := Ext.viewFaces (srcN x) part
abbrev canonicalG (x : W) := Ext.isRetained (srcN x) (Ext.retainedPairs (srcN x) CanB.e0)
abbrev canonicalInput (x : W) (part : List Nat) := viewInput x (canonicalA x part) (canonicalG x)

theorem canonical_part_range (x : W) (part : List Nat) (hp : part ∈ parts x) :
    (∀ f, f ∈ part → f < Ext.nFaces (srcN x)) ∧ part.length ≤ 1800 := by
  change part ∈ PropW.LocalComb.partsLoc.map (List.map (Ext.phiN (srcN x))) at hp
  obtain ⟨p, hp0, he⟩ := List.mem_map.mp hp
  rw [← he]
  have hshape : ∃ r, p = PropW.LocalComb.partR r := by
    simp only [PropW.LocalComb.partsLoc, List.mem_cons, List.not_mem_nil, or_false] at hp0
    rcases hp0 with h | h
    · exact ⟨0, h⟩
    · exact ⟨2, h⟩
  obtain ⟨r, hr⟩ := hshape
  rw [hr]
  constructor
  · intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    exact Ext.phiN_lt _ _ (List.mem_range.mp (List.mem_filter.mp hj).1)
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem canonical_A_inside (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (part : List Nat) (hp : part ∈ parts x) :
    ∀ a, a ∈ canonicalA x part → a < (Labels.mesh x).faces.length := by
  intro a ha
  have hperm := List.mergeSort_perm (part.map (Ext.actIdx (srcN x))) (fun a b => a ≤ b)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp ha)
  rw [(PropW.BodyView.body_faces Ext.coeffHeight x src hx _ (Labels.mesh_from_data x src hx)).1]
  exact PropW.BodyView.actIdx_lt _ _ ((canonical_part_range x part hp).1 f hf)

theorem canonical_input_valid (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (part : List Nat) (hp : part ∈ parts x) :
    DeterministicTreeChecker.InputValid (canonicalInput x part) := by
  have hv := canonical_view_valid x src hx part hp
  exact view_input_valid x _ _ hv.1 hv.2

theorem canonical_count (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (part : List Nat) (hp : part ∈ parts x) :
    (canonicalInput x part).length = part.length ∧
    (canonicalInput x part).length ≤ 1800 ∧
    (canonicalInput x part).length ≤ 1798 + 2*srcN x := by
  have hv := canonical_view_valid x src hx part hp
  have hl : (canonicalInput x part).length = part.length := by
    rw [view_count x _ _ hv.2]
    change ((part.map (Ext.actIdx (srcN x))).mergeSort _).length = part.length
    rw [(List.mergeSort_perm _ _).length_eq, List.length_map]
  have hp' := (canonical_part_range x part hp).2
  have hN := PropW.LocalComb.srcN_pos x src hx
  exact ⟨hl, by omega, by omega⟩

/-- Every original part face occurs in the actual sorted view list. -/
theorem canonical_face_mem (x : W) (part : List Nat) (f : Nat) (hf : f ∈ part) :
    Ext.actIdx (srcN x) f ∈ canonicalA x part := by
  exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_A_inside
#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_input_valid
#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_count
