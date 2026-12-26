import Bridge.WithinOutcome
import Bridge.WithinRows
import ConvexUnfolding.Nets.Canonical.WTableMargins
import ConvexUnfolding.Nets.Canonical.WCoreACoverage
import ConvexUnfolding.Nets.Canonical.WCoreBCoverage
import ConvexUnfolding.Nets.Canonical.WSweepAxes

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

open SectionI.PropW.IdentCore SectionI.Interface
open SingleCut SectionJ.TheoremT.SourcePhase
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open Chain
open Chain.Cuts hiding Table
open RationalTreeDevelopment SectionI.Fib
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    {p q H C A k f : Nat} {mask : List Bool}

open ConnectedDevelopment CanonicalTreeUnfolding
open SectionH.CountingExterior.ExteriorDecode

open SectionI.PropW.IdentCheck SectionI.PropW.BindData

private theorem a_regular_slots (s : Nat) (hs : s<10) : slotOK fcA stepsA rpA etListA vrListA s=true := by
  have he : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PureKeys.S0.slot
  · exact PureKeys.S1.slot
  · exact PureKeys.S2.slot
  · exact PureKeys.S3.slot
  · exact PureKeys.S4.slot
  · exact PureKeys.S5.slot
  · exact PureKeys.S6.slot
  · exact PureKeys.S7.slot
  · exact PureKeys.S8.slot
  · exact FloorRows.positive_slot

variable {reg} {L : Nat}

def certA (H : Nat) (fine : Precision I.problem p q L)
    (big : 2*Padded.count I.problem+2000 ≤ L) : Certificate leftTable I p q H where
  reps := wGlueA
  core := coreA
  code := PropW.lk 0 wCoreAData
  rows := wCoreRowA
  pairs := 21839
  count := 25585
  virtuals := 3
  size := by change 1750 ≤ 2048; decide
  classes := w_classes_a
  coords := w_coordinate_a
  sweep := w_explicit_a
  profile := w_profile_a
  row := left_row H fine big a_regular_slots
  virtual := fun i hi =>
    ⟨rfl,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,left_virtual H fine big a_regular_slots i hi⟩

def certB (H : Nat) (fine : Precision I.problem p q L) : Certificate rightTable I p q H where
  reps := wGlueB
  core := coreB
  code := PropW.lk 0 wCoreBData
  rows := wCoreRowB
  pairs := 363
  count := 393
  virtuals := 0
  size := by change 49 ≤ 2048; decide
  classes := w_classes_b
  coords := w_coordinate_b
  sweep := w_explicit_b
  profile := w_profile_b
  row := right_row H fine
  virtual := fun _ hi => False.elim (Nat.not_lt_zero _ hi)

theorem both {a : SingleCut.Column.Seats (Sum (Fin n) Bool)}
    {j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)}
    (z : Scene I reg p q H C A k f (hinges I reg a j))
    (fine : Precision I.problem p q L) (big : 2*Padded.count I.problem+2000 ≤ L)
    (space : 2*Padded.count I.problem+3500 ≤ f) :
    z.Same ∧ Mixed.ACap z := by
  have ready := live reg a j
  exact ⟨same z fine ready space (certA H fine big) (certB H fine),
    upper_caps z fine ready space (certA H fine big)⟩

end
end Bridge.Forward.Within
