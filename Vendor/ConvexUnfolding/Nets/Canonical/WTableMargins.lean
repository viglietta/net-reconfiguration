module

public import ConvexUnfolding.Nets.Canonical.WJointRowsA0
public import ConvexUnfolding.Nets.Canonical.WJointRowsA1
public import ConvexUnfolding.Nets.Canonical.WJointRowsA2
public import ConvexUnfolding.Nets.Canonical.WJointRowsA3
public import ConvexUnfolding.Nets.Canonical.WJointRowsA4
public import ConvexUnfolding.Nets.Canonical.WJointRowsA5
public import ConvexUnfolding.Nets.Canonical.WJointRowsA6
public import ConvexUnfolding.Nets.Canonical.WJointRowsA7
public import ConvexUnfolding.Nets.Canonical.WJointRowsA8
public import ConvexUnfolding.Nets.Canonical.WFloorSlot9
public import ConvexUnfolding.Nets.Canonical.WSlotCombination

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Row margins for the A table at the actual source height and box parameters

The field here is the inherited W table run. Its eta and virtual row bounds
use the source height of the selected reference output. Physical placement
and the active guard perturbation are separate from these coefficient bounds.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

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

theorem w_table_eta_margin (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (e : EtaRec) (he : e∈etListA) :
    muC*(1/(srcT x:Rat)*(1/(srcT x:Rat)))≤
      rowC fcA (Rows.fieldAt fcA stepsA (hgt (wParameters x o))) e.1 :=
  w_eta_margin_from_slots a_regular_slots H x src hx o hr e he

theorem w_table_virtual_margin (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (v : VRow) (hv : v∈vrListA) :
    muC*(1/(srcT x:Rat)*(1/(srcT x:Rat)))≤
      vrC (Rows.fieldAt fcA stepsA (hgt (wParameters x o))) v :=
  w_virtual_margin_from_slots a_regular_slots H x src hx o hr v hv

theorem w_table_pure_margin (x : W) (o : SectionD.BinarySourceAssembly.Output)
    (ch : List Nat) (hm : ch∈rpA) (c : Nat) (hc : c∈ch) :
    muC*(1/(srcT x:Rat)*(1/(srcT x:Rat)))≤
      rowC fcA (Rows.fieldAt fcA stepsA (hgt (wParameters x o))) c :=
  w_pure_margin_from_slots a_regular_slots x o ch hm c hc

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_table_pure_margin
#print axioms ConvexUnfolding.SectionJ.Canonical.w_table_eta_margin
#print axioms ConvexUnfolding.SectionJ.Canonical.w_table_virtual_margin
