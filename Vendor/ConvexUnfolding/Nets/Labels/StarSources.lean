module

public import ConvexUnfolding.Nets.Labels.StarBridge
public import ConvexUnfolding.Nets.Fibers.Star

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact source-star faces for every source-patch size

The source-neighbour lists and directed face map are related to the already
proved source-label incidence theorem. Both incident faces, their bounds and
their distinctness are derived symbolically for every source count. The
fallback face map is arbitrary and never used on a source-star edge.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem starPair_of_patch (N : Nat) (lf : Nat → Nat → Nat) (z w i k : Nat)
    (hi : i < N) (hk : k < 3)
    (hfaces : (lf z w = (patchEnds N i k).1 ∧ lf w z = (patchEnds N i k).2) ∨
      (lf z w = (patchEnds N i k).2 ∧ lf w z = (patchEnds N i k).1))
    (he : srcEdge (3*i+k) = (min z w, max z w)) : StarPair N lf z w := by
  obtain ⟨hne, h0, h1, _⟩ := label_incidence N i k hi hk
  have e0 : hasEdge (CanB.FF N (patchEnds N i k).1) (srcEdge (3*i+k)) = true :=
    (CanB.incid_src N i k hi hk _ (by omega)).mpr (Or.inl rfl)
  have e1 : hasEdge (CanB.FF N (patchEnds N i k).2) (srcEdge (3*i+k)) = true :=
    (CanB.incid_src N i k hi hk _ (by omega)).mpr (Or.inr rfl)
  rw [he] at e0 e1
  rcases hfaces with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨by rw [ha]; exact Nat.lt_of_le_of_lt h0 (by unfold Ext.nFaces; omega),
      by rw [hb]; exact Nat.lt_of_le_of_lt h1 (by unfold Ext.nFaces; omega),
      by rw [ha, hb]; exact hne, by rw [ha]; exact e0, by rw [hb]; exact e1⟩
  · exact ⟨by rw [ha]; exact Nat.lt_of_le_of_lt h1 (by unfold Ext.nFaces; omega),
      by rw [hb]; exact Nat.lt_of_le_of_lt h0 (by unfold Ext.nFaces; omega),
      by rw [ha, hb]; exact Ne.symm hne, by rw [ha]; exact e1, by rw [hb]; exact e0⟩

/-- Every neighbour in the source star has exactly the two specified incident full faces. -/
theorem star_pair_source (N : Nat) (rest : Nat → Nat → Nat) (i : Nat)
    (hi : i < N) (w : Nat) (hw : w ∈ DS.nbS N (285+i)) :
    StarPair N (DS.lfP N rest) (285+i) w := by
  rcases ST.nbS_cases N (285+i) w hw with rfl | rfl | ⟨rfl, hn⟩ | rfl
  · apply starPair_of_patch N (DS.lfP N rest) (285+i) (DS.prevS (285+i)) i 0 hi (by decide)
    · rw [patchEnds_explicit N i 0 hi]
      simp only [ite_true]
      exact Or.inl ⟨DS.sf5 N rest i hi, DS.sf6 N rest i hi⟩
    · rw [Nat.add_zero, BE.srcEdge_rung]
      exact BE.pair_lo _ _ (BE.prevS_lt i)
  · apply starPair_of_patch N (DS.lfP N rest) (285+i) 0 i 1 hi (by decide)
    · rw [patchEnds_explicit N i 1 hi]
      simp only [show ¬ ((1:Nat) = 0) by decide, ite_false, ite_true]
      refine Or.inr ⟨?_, DS.sf1 N rest i hi⟩
      rw [DS.sf3 N rest i hi]
      split <;> omega
    · rw [BE.srcEdge_x0]
      exact BE.pair_lo _ _ (by omega)
  · have hi' : i+1 < N := by omega
    apply starPair_of_patch N (DS.lfP N rest) (285+i) (285+i+1) (i+1) 0 hi' (by decide)
    · rw [patchEnds_explicit N (i+1) 0 hi']
      simp only [ite_true]
      exact Or.inr ⟨DS.sf7 N rest i hi', DS.sf8 N rest i hi'⟩
    · rw [Nat.add_zero, BE.srcEdge_rung, show 285+(i+1) = 285+i+1 by omega, BE.prevS_succ]
      exact BE.pair_hi _ _ (by omega)
  · apply starPair_of_patch N (DS.lfP N rest) (285+i) 1 i 2 hi (by decide)
    · rw [patchEnds_explicit N i 2 hi]
      simp only [show ¬ ((2:Nat) = 0) by decide, show ¬ ((2:Nat) = 1) by decide, ite_false]
      refine Or.inl ⟨DS.sf2 N rest i hi, ?_⟩
      rw [DS.sf4 N rest i hi]
      split <;> omega
    · rw [BE.srcEdge_x1]
      exact BE.pair_lo _ _ (by omega)

/-- The corrected global face map has the same source-star correspondence. -/
theorem star_pair_source_corrected (N i : Nat) (hi : i < N) (w : Nat)
    (hw : w ∈ DS.nbS N (285+i)) : StarPair N (ST.lfR N) (285+i) w := by
  have h := star_pair_source N (fun a b => 2*N+1+DF.lfE a b) i hi w hw
  unfold StarPair at h ⊢
  rw [ST.lfR_src N (285+i) w (Or.inl (by omega)), ST.lfR_src N w (285+i) (Or.inr (by omega))]
  exact h

end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.star_pair_source
#print axioms ConvexUnfolding.SectionJ.Labels.star_pair_source_corrected
