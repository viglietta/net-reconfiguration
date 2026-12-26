module

public import ConvexUnfolding.Nets.Canonical.FieldWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Row checks on a proved recurrence table

The finite row tests include every face/corner bound needed to substitute a
locally certified table into the unchanged W4 slot checker.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatData

noncomputable section

def boundedRowTest (fc : Nat → Tri3) (U : Nat → Nat → Point Rat)
    (n slot c : Nat) (lo : Rat) : Bool :=
  decide (dA c < n) && decide (dB c < n) && slotTest slot (rowC fc U c) lo

def boundedVirtualTest (U : Nat → Nat → Point Rat) (n slot : Nat) (v : VRow) : Bool :=
  decide (v.1 < n) && decide (v.2.1 < n) && decide (v.2.2.1 < 3) && decide (v.2.2.2.1 < 3) &&
    slotTest slot (vrC U v) (vrLo v slot)

theorem boundedRowTest_transfer (fc : Nat → Tri3) (U V : Nat → Nat → Point Rat)
    (n slot c : Nat) (lo : Rat)
    (he : ∀ h k, h < n → k < 3 → V h k = U h k)
    (hc : boundedRowTest fc U n slot c lo = true) : slotTest slot (rowC fc V c) lo = true := by
  simp only [boundedRowTest, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [rowC_congr_bounded fc V U n c hc.1.1 hc.1.2 he]
  exact hc.2

theorem vrC_congr_bounded (U V : Nat → Nat → Point Rat) (n : Nat) (v : VRow)
    (ha : v.1 < n) (hb : v.2.1 < n) (hi : v.2.2.1 < 3) (hj : v.2.2.2.1 < 3)
    (he : ∀ h k, h < n → k < 3 → U h k = V h k) : vrC U v = vrC V v := by
  unfold vrC vrowVal
  rw [he _ _ hb hj, he _ _ ha hi]

theorem boundedVirtualTest_transfer (U V : Nat → Nat → Point Rat) (n slot : Nat) (v : VRow)
    (he : ∀ h k, h < n → k < 3 → V h k = U h k)
    (hc : boundedVirtualTest U n slot v = true) : slotTest slot (vrC V v) (vrLo v slot) = true := by
  simp only [boundedVirtualTest, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [vrC_congr_bounded V U n v hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 he]
  exact hc.2

/-- The candidate table disappears from the final inherited slot certificate. -/
theorem slotOK_of_witness (fc : Nat → Tri3) (ss : List Step)
    (U : Nat → Nat → Point Rat) (n slot : Nat)
    (rp : List (List Nat)) (et : List EtaRec) (vr : List VRow)
    (he : ∀ h k, h < n → k < 3 → slotF fc ss slot h k = U h k)
    (hp : ∀ ch, ch ∈ rp → ch.all (fun c => boundedRowTest fc U n slot c (loPure slot)) = true)
    (het : ∀ e, e ∈ et → boundedRowTest fc U n slot e.1 (etaLo e slot) = true)
    (hv : ∀ v, v ∈ vr → boundedVirtualTest U n slot v = true) :
    slotOK fc ss rp et vr slot = true := by
  unfold slotOK
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ch hch c hc
    exact boundedRowTest_transfer fc U _ n slot c _ he (List.all_eq_true.mp (hp ch hch) c hc)
  · intro e he'
    exact boundedRowTest_transfer fc U _ n slot e.1 _ he (het e he')
  · intro v hv'
    exact boundedVirtualTest_transfer U _ n slot v he (hv v hv')

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.slotOK_of_witness
