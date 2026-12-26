module

public import ConvexUnfolding.Nets.Labels.StarSources

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Fixed helper and baseline star faces in the corrected global indexing

The inherited fixed-star certificates already prove the two distinct directed
incident faces. This module transports them to the full reference mesh for
every source count. No literal certificate is recomputed.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem dirIn_hasEdge (t : Nat × Nat × Nat) (a b : Nat)
    (h : DF.dirIn t a b = true) : hasEdge t (min a b, max a b) = true := by
  obtain ⟨x, y, z⟩ := t
  simp only [DF.dirIn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;>
    simp [hasEdge, edgeOf, Nat.min_comm, Nat.max_comm]

theorem hasEdge_ext_small (N q z w : Nat) (hq : q < 1797)
    (hz : z < 285) (hw : w < 285) (he : hasEdge (F0 q) (min z w, max z w) = true) :
    hasEdge (CanB.FF N (2*N+1+q)) (min z w, max z w) = true := by
  rw [CanB.FF_ext N _ (by omega) (by omega), show 2*N+1+q-(2*N+1) = q by omega]
  have hs : shiftPair N (min z w, max z w) = (min z w, max z w) := by
    unfold shiftPair
    rw [sh_small (by omega), sh_small (by omega)]
  have h := hasEdge_shift N (F0 q) (min z w, max z w)
  rw [hs] at h
  rw [h]
  exact he

theorem starPair_of_exterior (N : Nat) (lf : Nat → Nat → Nat) (z w q r : Nat)
    (hz : z < 285) (hw : w < 285) (hq : q < 1797) (hr : r < 1797) (hne : q ≠ r)
    (h0 : lf z w = 2*N+1+q) (h1 : lf w z = 2*N+1+r)
    (he0 : hasEdge (F0 q) (min z w, max z w) = true)
    (he1 : hasEdge (F0 r) (min z w, max z w) = true) : StarPair N lf z w := by
  unfold StarPair
  rw [h0, h1]
  exact ⟨by unfold Ext.nFaces; omega, by unfold Ext.nFaces; omega, by omega,
    hasEdge_ext_small N q z w hq hz hw he0, hasEdge_ext_small N r z w hr hz hw he1⟩

/-- Every fixed helper/baseline neighbour has exactly the corrected two incident faces. -/
theorem star_pair_fixed (N z : Nat) (hz1 : 10 ≤ z) (hz2 : z < 217)
    (w : Nat) (hw : w ∈ DF.nbF z) : StarPair N (ST.lfR N) z w := by
  obtain ⟨_, _, hwb, _, hpairs⟩ := DF.fixed_disk z hz1 hz2
  obtain ⟨hq, hdir0, hr, hdir1, hne⟩ := hpairs w hw
  have hw' := hwb w hw
  apply starPair_of_exterior N (ST.lfR N) z w (DF.lfE z w) (DF.lfE w z)
    (by omega) hw' (by omega) (by omega) hne
  · rw [ST.lfR_eq N z w (by omega)]
    unfold DF.lfN
    rw [DF.lfP_fixed N _ z w (by omega) hw' (Or.inl (by omega))]
  · rw [ST.lfR_eq N w z (by omega)]
    unfold DF.lfN
    rw [DF.lfP_fixed N _ w z hw' (by omega) (Or.inr (by omega))]
  · exact dirIn_hasEdge _ _ _ hdir0
  · simpa only [Nat.min_comm, Nat.max_comm] using dirIn_hasEdge _ _ _ hdir1

end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.dirIn_hasEdge
#print axioms ConvexUnfolding.SectionJ.Labels.hasEdge_ext_small
#print axioms ConvexUnfolding.SectionJ.Labels.star_pair_fixed
