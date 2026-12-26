module

public import ConvexUnfolding.Nets.Labels.StarRoots

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual-body identification of all registered disk-star edges

The point-table inverse and the composition of reference, actual-mesh, and
traversal indices identify the corrected stars with concrete mesh edges.
`label_id` covers any subset of the inherited disk domain. The independent
source-star version permits an arbitrary fallback map and specializes exactly
to the two-source set consumed by `RT.hhinge_badBlock`.

These are label/incidence statements for every mask. They need neither an
accepted-mask premise nor a geometric transfer or classification hypothesis.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation

noncomputable section

/-- Full reference-face index, mapped first to the actual mesh and then to its traversal. -/
def faceInTree (x mask : W) (f : Nat) : Nat :=
  sourceToOrder (traversal (mesh x) mask) (Ext.actIdx (srcN x) f)

/-- Concrete mesh-edge identification on every selected part of the corrected disk domain. -/
theorem label_id (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (mask : W) (S : List Nat) (hS : ∀ z ∈ S, ST.Dom (srcN x) z) :
    RT.LabelId (srcN x) (mesh x) mask (labelOfData (data x))
      (fun z w => faceInTree x mask (ST.lfR (srcN x) z w)) S (ST.nbAll (srcN x)) := by
  apply labelId_of_star_pairs x src hx mask (ST.lfR (srcN x)) S (ST.nbAll (srcN x))
  intro z hz w hw
  exact star_pair_all (srcN x) z (Val.srcN_pos x src hx) (hS z hz) w hw

/-- Source-star identification, independent of the fallback for nonsource edges. -/
theorem source_label_id (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (mask : W) (rest : Nat → Nat → Nat) (S : List Nat)
    (hS : ∀ z ∈ S, 285 ≤ z ∧ z < 285 + srcN x) :
    RT.LabelId (srcN x) (mesh x) mask (labelOfData (data x))
      (fun z w => faceInTree x mask (DS.lfP (srcN x) rest z w)) S (DS.nbS (srcN x)) := by
  apply labelId_of_star_pairs x src hx mask (DS.lfP (srcN x) rest) S (DS.nbS (srcN x))
  intro z hz w hw
  obtain ⟨hz1, hz2⟩ := hS z hz
  obtain ⟨i, rfl⟩ : ∃ i, z = 285+i := ⟨z-285, by omega⟩
  exact star_pair_source (srcN x) rest i (by omega) w hw

/-- The exact label-identification premise of `RT.hhinge_badBlock` for the actual body. -/
theorem bad_block_label_id (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W) (rest : Nat → Nat → Nat)
    (t : Nat) (ht : t < (BinarySource.compileSource src).triples) (s : Bool) :
    RT.LabelId (3*(BinarySource.compileSource src).triples) (mesh x) mask (labelOfData (data x))
      (fun z w => faceInTree x mask (DS.lfP (3*(BinarySource.compileSource src).triples) rest z w))
      [285 + BE.kOf s t, 285 + BE.kOf s t + 1]
      (DS.nbS (3*(BinarySource.compileSource src).triples)) := by
  rw [← srcN_of_parse hx]
  apply source_label_id x src hx mask rest
  intro z hz
  rw [srcN_of_parse hx]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> cases s <;> simp only [BE.kOf, Bool.false_eq_true, ite_false, ite_true] <;> omega

end
end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.label_id
#print axioms ConvexUnfolding.SectionJ.Labels.source_label_id
#print axioms ConvexUnfolding.SectionJ.Labels.bad_block_label_id
