module

public import ConvexUnfolding.Nets.Tables.NominalSlotData
public import ConvexUnfolding.Nets.Tables.FieldPhase

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact canonical component selected by the unchanged propagation

No field value is evaluated. The recorded three-component label determines
which root run is present, and therefore the source phase selected by fieldOf.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.LabelStable
open ConvexUnfolding.ConnectedDevelopment (Reach)

theorem canonicalRoot_lt (c : Nat) (hc : c<3) : canonicalRoot c<1797 := by
  obtain ⟨h0,h1,h2,_⟩ := Canonical.all_bridge_labels
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

theorem canonicalComponent_root (c : Nat) (hc : c<3) :
    canonicalComponent (canonicalRoot c)=c := by
  obtain ⟨_,_,_,h0,h1,h2⟩ := Canonical.all_bridge_labels
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl
  · unfold canonicalComponent canonicalRoot
    rw [h0]
    decide
  · unfold canonicalComponent canonicalRoot
    rw [h1]
    decide
  · unfold canonicalComponent canonicalRoot
    rw [h2]
    decide

theorem canonical_label_stable :
    stableB (selEdges 1 e0 allV) DecodeData.L_all.flatten=true := by
  have h := (treeParts_stable DecodeData.tp_all.2).1
  rwa [DecodeData.tp_all.1] at h

theorem canonical_label_adj (f g : Nat) (hf : f<1797) (hg : g<1797)
    (h : Adj (selEdges 1 e0 allV) f g) :
    lk 64 DecodeData.L_all 0 f=lk 64 DecodeData.L_all 0 g := by
  have he := stable_adj canonical_label_stable f g h
  rwa [lab_lk DecodeData.L_all shape_all.1 shape_all.2 f hf,
    lab_lk DecodeData.L_all shape_all.1 shape_all.2 g hg] at he

theorem canonical_adj_label (N : Nat) (L : LayoutState) (f : Nat)
    (gab : Nat × Nat × Nat) (hm : gab∈adjOf (selectedHinges N e0 L) f) :
    lk 64 DecodeData.L_all 0 f=lk 64 DecodeData.L_all 0 gab.1 := by
  have hb := adjOf_both_lt _ (selectedHinges_faces N e0 L) f gab hm
  apply canonical_label_adj f gab.1 hb.1 hb.2
  apply (selected_domain_iff N e0 L f gab.1).mp
  exact List.mem_map.mpr ⟨gab,hm,rfl⟩

theorem propagate_property (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)
    (hb : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (hr : root<1797)
    (S : Nat → Prop) (hroot : S root)
    (hstep : ∀ f, S f → ∀ gab, gab∈adjOf sel f → S gab.1)
    (q : Nat) (hv : ((propagate P H N L sel root).getD q none).isSome=true) : S q := by
  have ht := propagate_ptree P H N L sel root hb hr q hv
  clear hv
  induction ht with
  | base => exact hroot
  | step _ ha _ _ _ ih => exact hstep _ ih _ ha

theorem canonical_propagate_component (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (c : Nat) (hc : c<3) (q : Nat)
    (hv : ((propagate P H N L (selectedHinges N e0 L) (canonicalRoot c)).getD q none).isSome=true) :
    canonicalComponent q=c := by
  have hp := propagate_property P H N L (selectedHinges N e0 L) (canonicalRoot c)
    (selectedHinges_faces N e0 L) (canonicalRoot_lt c hc)
    (fun q => lk 64 DecodeData.L_all 0 q=lk 64 DecodeData.L_all 0 (canonicalRoot c)) rfl
    (fun f hf gab hm => (canonical_adj_label N L f gab hm).symm.trans hf) q hv
  calc
    canonicalComponent q = canonicalComponent (canonicalRoot c) := by
      unfold canonicalComponent
      rw [hp]
    _ = c := canonicalComponent_root c hc

theorem canonical_propagate_isSome_iff (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (c : Nat) (hc : c<3) (q : Nat) (hq : q<1797) :
    ((propagate P H N L (selectedHinges N e0 L) (canonicalRoot c)).getD q none).isSome=true ↔
      canonicalComponent q=c := by
  constructor
  · exact canonical_propagate_component P H N L c hc q
  · intro he
    obtain ⟨d,hd,hr,hreach⟩ := canonical_bridge_reach q hq
    have hp := selected_propagate_complete P H N e0 L _ hr q hreach
    have hde : d=c := (canonical_propagate_component P H N L d hd q hp).symm.trans he
    subst hde
    exact hp

theorem canonical_component_find (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (q : Nat) (hq : q<1797) :
    ([0,1,2].find? (fun c =>
      ((propagate P H N L (selectedHinges N e0 L) (canonicalRoot c)).getD q none).isSome))=
        some (canonicalComponent q) := by
  have he : ([0,1,2].find? (fun c =>
      ((propagate P H N L (selectedHinges N e0 L) (canonicalRoot c)).getD q none).isSome))=
      [0,1,2].find? (fun c => decide (canonicalComponent q=c)) := by
    apply find?_congr_mem
    intro c hm
    have hc : c<3 := by
      have hh : c=0 ∨ c=1 ∨ c=2 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hm
      omega
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using canonical_propagate_isSome_iff P H N L c hc q hq
  rw [he]
  have hc := canonicalComponent_lt q
  rcases (show canonicalComponent q=0 ∨ canonicalComponent q=1 ∨ canonicalComponent q=2 by omega)
    with h0|h1|h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonical_propagate_isSome_iff
#print axioms ConvexUnfolding.SectionJ.Registered.canonical_component_find
