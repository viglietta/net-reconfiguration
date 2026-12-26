import Bridge.WithinMargins
import Bridge.FirstWindow
import ConvexUnfolding.Nets.Canonical.WJointRowsA10
import ConvexUnfolding.Nets.Canonical.WMassBoxes
import ConvexUnfolding.Nets.Canonical.WCoreAData

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open SingleCut
open Chain.Cuts hiding Table
open SectionI.Interface SectionC.DyadicBounds
variable {n : Nat} (I : Instance n) (p q H : Nat)

def Regular : Prop :=
  ∀ s : Nat, s < 10 → slotOK fcA stepsA rpA etListA vrListA s = true

private theorem a_eta_slots (slots : Regular) (e : EtaRec) (he : e∈etListA) (s : Nat) (hs : s<11) :
    slotTest s (rowC fcA (slotF fcA stepsA s) e.1) (heightSlotLower (etaLo e) s)=true := by
  by_cases h : s=10
  · subst s
    exact PureKeys.S10.eta_slot e he
  · rw [heightSlotLower,ite_eq_right h]
    exact (slotOK_sound fcA stepsA rpA etListA vrListA s (slots s (by omega))).2.1 e he

private theorem a_virtual_slots (slots : Regular) (v : VRow) (hv : v∈vrListA) (s : Nat) (hs : s<11) :
    slotTest s (vrC (slotF fcA stepsA s) v) (heightSlotLower (vrLo v) s)=true := by
  by_cases h : s=10
  · subst s
    exact PureKeys.S10.virtual_slot v hv
  · rw [heightSlotLower,ite_eq_right h]
    exact (slotOK_sound fcA stepsA rpA etListA vrListA s (slots s (by omega))).2.2 v hv

variable {I p q} {L : Nat} (fine : Chain.Precision I.problem p q L)
    (big : 2*Padded.count I.problem+2000 ≤ L)

include fine big in
theorem polynomial (R : RowPoly) (hc : rowCertOK R = true) :
    let t := θ I p q
    rowMargin (Padded.T I.problem) ≤ R.eval (t 0) (t 1) (t 2) (t 3) (t 4*t 4/csC) := by
  exact Baseline.actual R hc (FixedReference.J I) (Padded.T I.problem) _
    (LoadScale.J_positive _ _ _) (LoadScale.J_le _ _ _) (Chain.first_window _ fine big).2

variable (slots : Regular)
include slots

private theorem ordinary (I : Instance n) (p q : Nat)
    (ch : List Nat) (hm : ch ∈ rpA) (c : Nat) (hc : c ∈ ch) :
    rowMargin (Padded.T I.problem) ≤ rowC fcA (idealField I p q leftTable) c := by
  have hSlot (s : Nat) (hs : s<11) : slotTest s (rowC fcA (slotF fcA stepsA s) c) (loPure s)=true := by
    by_cases h : s=10
    · subst s
      exact PureKeys.S10.pure_slot ch hm c hc
    · exact (slotOK_sound fcA stepsA rpA etListA vrListA s (slots s (by omega))).1 ch hm c hc
  have h := row_lower fcA stepsA a_steps_ok c loPure hSlot (θ I p q)
  have hsum (θ : Nat → Rat) : loPure 0+θ 0*θ 0*loPure 6+θ 1*θ 1*loPure 7+
      θ 2*θ 2*loPure 8+θ 3*θ 3*loPure 9+θ 4*θ 4*loPure 10=muC*(θ 3*θ 3) := by
    change 0+θ 0*θ 0*0+θ 1*θ 1*0+θ 2*θ 2*0+θ 3*θ 3*muC+θ 4*θ 4*0=_
    grind
  rw [hsum] at h
  exact h

include fine big in
theorem eta_margin (e : EtaRec) (he : e ∈ etListA) :
    rowMargin (Padded.T I.problem) ≤ rowC fcA (idealField I p q leftTable) e.1 :=
  Rat.le_trans (polynomial fine big _ (WMassBox.eta_box e he))
    (mass_row_lower fcA stepsA a_steps_ok e.1 (etaLo e) (θ I p q) (a_eta_slots slots e he))

include fine big in
theorem source_margin (v : VRow) (hv : v ∈ vrListA) :
    rowMargin (Padded.T I.problem) ≤ vrC (idealField I p q leftTable) v :=
  Rat.le_trans (polynomial fine big _ (WMassBox.virtual_box v hv))
    (mass_virtual_lower fcA stepsA a_steps_ok v (vrLo v) (θ I p q) (a_virtual_slots slots v hv))

omit slots in
private theorem chunksA : wChunkShape rpA 360 62 = true := by decide +kernel
omit slots in
private theorem chunksB : wChunkShape rpB 6 9 = true := by decide +kernel

include fine
omit slots in
theorem right_row (i : Nat) (hi : i < 393) :
    rowMargin (Padded.T I.problem)/2 < rowC fcB (computed rightTable I p q H) (wCoreRowB i) := by
  obtain ⟨b,hb,hc⟩ := w_chunk_member rpB 6 9 i (by decide) chunksB hi
  exact actual_row H fine rightTable _ (rowsB_lower (θ I p q) b hb _ hc)

include big
theorem left_row (i : Nat) (hi : i < 25585) :
    rowMargin (Padded.T I.problem)/2 < rowC fcA (computed leftTable I p q H) (wCoreRowA i) := by
  apply actual_row H fine leftTable
  by_cases h : i < 23102
  · obtain ⟨b,hb,hc⟩ := w_chunk_member rpA 360 62 i (by decide) chunksA h
    rw [wCoreRowA,ite_eq_left h]
    exact ordinary slots I p q b hb _ hc
  · have he : i-23102 < nEtaA := by change i-23102 < 2483; omega
    have hm : etaRec (i-23102) ∈ etListA := List.mem_map.mpr ⟨_,List.mem_range.mpr he,rfl⟩
    rw [wCoreRowA,ite_eq_right h,show leftTable.fc = fcA from rfl]
    simpa only [etaRec] using eta_margin fine big slots (etaRec (i-23102)) hm

theorem left_virtual (i : Nat) (hi : i < 3) :
    rowMargin (Padded.T I.problem)/2 < vrC (computed leftTable I p q H) (vRec i) := by
  have hv : vRec i ∈ vrListA := List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩
  exact actual_virtual H fine leftTable _ hv (source_margin fine big slots _ hv)

end
end Bridge.Forward.Within
