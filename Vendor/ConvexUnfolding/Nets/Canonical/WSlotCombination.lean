module

public import ConvexUnfolding.Nets.Canonical.WJointRowsA10
public import ConvexUnfolding.Nets.Canonical.WMassBoxes
public import ConvexUnfolding.Nets.Canonical.WParameters
public import ConvexUnfolding.Nets.Canonical.SourceWindow
public import ConvexUnfolding.Nets.PropW.BoxCert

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

private theorem a_eta_slots (slots : ∀ s : Nat, s<10 → slotOK fcA stepsA rpA etListA vrListA s=true) (e : EtaRec) (he : e∈etListA) (s : Nat) (hs : s<11) :
    slotTest s (rowC fcA (slotF fcA stepsA s) e.1) (heightSlotLower (etaLo e) s)=true := by
  by_cases h : s=10
  · subst s
    exact PureKeys.S10.eta_slot e he
  · rw [heightSlotLower,if_neg h]
    exact (slotOK_sound fcA stepsA rpA etListA vrListA s (slots s (by omega))).2.1 e he

private theorem a_virtual_slots (slots : ∀ s : Nat, s<10 → slotOK fcA stepsA rpA etListA vrListA s=true) (v : VRow) (hv : v∈vrListA) (s : Nat) (hs : s<11) :
    slotTest s (vrC (slotF fcA stepsA s) v) (heightSlotLower (vrLo v) s)=true := by
  by_cases h : s=10
  · subst s
    exact PureKeys.S10.virtual_slot v hv
  · rw [heightSlotLower,if_neg h]
    exact (slotOK_sound fcA stepsA rpA etListA vrListA s (slots s (by omega))).2.2 v hv

private theorem w_poly_margin (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (R : RowPoly) (hc : rowCertOK R=true) :
    let θ := wParameters x o
    muC*(1/(srcT x:Rat)*(1/(srcT x:Rat)))≤R.eval (θ 0) (θ 1) (θ 2) (θ 3) (θ 4*θ 4/csC) := by
  have hT : 1≤srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  exact rowCert_sound_actual R hc (srcN x) (srcT x) hT _ (SourceWindow.reference_window H x src hx o hr).2

theorem w_eta_margin_from_slots (slots : ∀ s : Nat, s<10 → slotOK fcA stepsA rpA etListA vrListA s=true) (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (e : EtaRec) (he : e∈etListA) :
    muC*(1/(srcT x:Rat)*(1/(srcT x:Rat)))≤
      rowC fcA (Rows.fieldAt fcA stepsA (hgt (wParameters x o))) e.1 :=
  Rat.le_trans (w_poly_margin H x src hx o hr _ (WMassBox.eta_box e he))
    (mass_row_lower fcA stepsA a_steps_ok e.1 (etaLo e) (wParameters x o) (a_eta_slots slots e he))

theorem w_virtual_margin_from_slots (slots : ∀ s : Nat, s<10 → slotOK fcA stepsA rpA etListA vrListA s=true) (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (v : VRow) (hv : v∈vrListA) :
    muC*(1/(srcT x:Rat)*(1/(srcT x:Rat)))≤
      vrC (Rows.fieldAt fcA stepsA (hgt (wParameters x o))) v :=
  Rat.le_trans (w_poly_margin H x src hx o hr _ (WMassBox.virtual_box v hv))
    (mass_virtual_lower fcA stepsA a_steps_ok v (vrLo v) (wParameters x o) (a_virtual_slots slots v hv))

theorem w_pure_margin_from_slots (slots : ∀ s : Nat, s<10 → slotOK fcA stepsA rpA etListA vrListA s=true) (x : W) (o : SectionD.BinarySourceAssembly.Output)
    (ch : List Nat) (hm : ch∈rpA) (c : Nat) (hc : c∈ch) :
    muC*(1/(srcT x:Rat)*(1/(srcT x:Rat)))≤
      rowC fcA (Rows.fieldAt fcA stepsA (hgt (wParameters x o))) c := by
  have hSlot (s : Nat) (hs : s<11) : slotTest s (rowC fcA (slotF fcA stepsA s) c) (loPure s)=true := by
    by_cases h : s=10
    · subst s
      exact PureKeys.S10.pure_slot ch hm c hc
    · exact (slotOK_sound fcA stepsA rpA etListA vrListA s (slots s (by omega))).1 ch hm c hc
  have h := row_lower fcA stepsA a_steps_ok c loPure hSlot (wParameters x o)
  have hsum (θ : Nat → Rat) : loPure 0+θ 0*θ 0*loPure 6+θ 1*θ 1*loPure 7+
      θ 2*θ 2*loPure 8+θ 3*θ 3*loPure 9+θ 4*θ 4*loPure 10=muC*(θ 3*θ 3) := by
    change 0+θ 0*θ 0*0+θ 1*θ 1*0+θ 2*θ 2*0+θ 3*θ 3*muC+θ 4*θ 4*0=_
    grind
  rw [hsum] at h
  exact h

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_pure_margin_from_slots
#print axioms ConvexUnfolding.SectionJ.Canonical.w_eta_margin_from_slots
#print axioms ConvexUnfolding.SectionJ.Canonical.w_virtual_margin_from_slots
