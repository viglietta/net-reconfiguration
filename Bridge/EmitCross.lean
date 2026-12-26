import Bridge.EmitEdgePay
import Bridge.EmitCrossCosts

namespace Bridge.Forward.Scene
open ConvexUnfolding MaskAdapter SectionI SectionI.Strong PairClasses
open SectionI.PropW SectionC.DyadicBounds SingleCut GuardErrors Chain.Cuts
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 450000
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

def Same : Prop :=
  ∀ i j, i < 1797 → j < 1797 → i ≠ j → CanB.bList.contains i = CanB.bList.contains j →
    Unglued M mask (reg.join.face i) (reg.join.face j) →
    Drawing.Apart (z.actual (reg.join.face i)) (z.actual (reg.join.face j))

theorem cross {L i j : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (sufficient : protection (Padded.count I.problem) ≤
      fractionBits (Padded.count I.problem) f + 150)
    (h : Margins z.localSpeed (radius (protection (Padded.count I.problem))))
    (hi : i < 1797) (hj : j < 1797)
    (a : CanB.bList.contains i = false) (b : CanB.bList.contains j = true) :
    Drawing.Apart (z.actual (reg.join.face i)) (z.actual (reg.join.face j)) := by
  have small := z.reserve 1854 (by unfold protection at sufficient; omega)
  have rate := z.reserve _ sufficient
  rcases cross_paid h (radius_pos _) hi hj a b with pay|pay
  · exact z.pay fine ready hi hj small rate pay
  · exact (z.pay fine ready hj hi small rate pay).symm

theorem exterior {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (sufficient : protection (Padded.count I.problem) ≤
      fractionBits (Padded.count I.problem) f + 150)
    (h : Margins z.localSpeed (radius (protection (Padded.count I.problem))))
    (same : z.Same) : z.Exterior := by
  intro i j hi hj ne u
  by_cases c : CanB.bList.contains i = CanB.bList.contains j
  · exact same i j hi hj (fun e => ne (congrArg reg.join.face e)) c u
  cases a : CanB.bList.contains i <;> cases b : CanB.bList.contains j
  · exact False.elim (c (a.trans b.symm))
  · exact z.cross fine ready sufficient h hi hj a b
  · exact (z.cross fine ready sufficient h hj hi b a).symm
  · exact False.elim (c (a.trans b.symm))

theorem exterior_of_drift {L : Nat} {W : Rat}
    {a : SingleCut.Column.Seats (Sum (Fin n) Bool)}
    {j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)}
    (y : Scene I reg p q H C A k f (hinges I reg a j))
    (fit : fits I reg a j)
    (fine : Chain.Precision I.problem p q L)
    (sufficient : protection (Padded.count I.problem) ≤ fractionBits (Padded.count I.problem) f + 150)
    (space : 2*Padded.count I.problem+1397 ≤ L)
    (win : WWindow (Padded.T I.problem) W)
    (h : Drift I reg a j y.localSpeed L W) (same : y.Same) : y.Exterior :=
  y.exterior fine (canonical reg a j) sufficient
    (drift_margins I reg a j fit fine.two space win h) same

end
end Bridge.Forward.Scene
