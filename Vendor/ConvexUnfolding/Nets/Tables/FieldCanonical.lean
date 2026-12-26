module

public import ConvexUnfolding.Nets.Tables.FieldDomainGraph
public import ConvexUnfolding.Nets.Canonical.PartsData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The canonical actual field is defined on every exterior face

inherited label stability, DecodeData.tp_all and CanB.fieldOf.

The canonical label certificate has three roots, represented by the three
source bridges. Reachability and actual propagation completeness therefore
make fieldOf present on all 1797 faces, uniformly in every rational reference
geometry and height function. No rational field value is evaluated.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.LabelStable
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython (sel_in allV_lt)
open ConvexUnfolding.ConnectedDevelopment (Reach)

theorem canonical_bridge_reach (q : Nat) (hq : q<1797) :
    ∃ c, c<3 ∧ (I0 (portIdx c)).1<1797 ∧
      Reach (Adj (selEdges 1 e0 allV)) (I0 (portIdx c)).1 q := by
  have hes : ∀ p, p∈selEdges 1 e0 allV → p.1<1797 ∧ p.2<1797 := by
    intro p hp
    exact ⟨(sel_in e0 allV allV_lt p hp).1,(sel_in e0 allV allV_lt p hp).2.1⟩
  have hlookup : ∀ u, u<1797 → labAt (labels 1797 (selEdges 1 e0 allV)) u=lk 64 DecodeData.L_all 0 u := by
    intro u hu
    rw [DecodeData.tp_all.1]
    exact lab_lk DecodeData.L_all shape_all.1 shape_all.2 u hu
  have hlt := labels_lt 1797 (selEdges 1 e0 allV) q hq
  have hid := label_idem (labels_inv 1797 (selEdges 1 e0 allV))
    (labels_stable 1797 (selEdges 1 e0 allV) hes) q
  have hm : labAt (labels 1797 (selEdges 1 e0 allV)) q∈
      (List.range 1797).filter (fun u => allV u && lk 64 DecodeData.L_all 0 u==u) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt,?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq]
    refine ⟨by simpa only [allV,decide_eq_true_eq] using hlt,?_⟩
    rw [← hlookup _ hlt]
    exact hid
  rw [all_root_filter] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  obtain ⟨hb0,hb1,hb2,hl0,hl1,hl2⟩ := all_bridge_labels
  rcases hm with h0|h1|h141
  · refine ⟨2,by decide,hb2,reach_of_label (labels_inv 1797 (selEdges 1 e0 allV)) ?_⟩
    rw [hlookup _ hb2,hl2,h0]
  · refine ⟨0,by decide,hb0,reach_of_label (labels_inv 1797 (selEdges 1 e0 allV)) ?_⟩
    rw [hlookup _ hb0,hl0,h1]
  · refine ⟨1,by decide,hb1,reach_of_label (labels_inv 1797 (selEdges 1 e0 allV)) ?_⟩
    rw [hlookup _ hb1,hl1,h141]

theorem fieldWith_isSome (lp : Nat → Q2) (prop : Nat → List (Option (Rat × Q2)))
    (ph : List (Rat × Q2)) (cs : Nat → Q2 → Q2) (q : Nat)
    (h : ∃ c, c<3 ∧ ((prop (I0 (portIdx c)).1).getD q none).isSome=true) :
    (fieldWith lp prop ph cs q).isSome=true := by
  unfold fieldWith
  rw [Option.isSome_map,List.isSome_find?]
  apply List.any_eq_true.mpr
  obtain ⟨c,hc,hh⟩ := h
  have hcases : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hcases with rfl|rfl|rfl
  · exact ⟨0,by simp,by simpa only [List.map,List.getD_cons_zero,List.getD_cons_succ] using hh⟩
  · exact ⟨1,by simp,by simpa only [List.map,List.getD_cons_zero,List.getD_cons_succ] using hh⟩
  · exact ⟨2,by simp,by simpa only [List.map,List.getD_cons_zero,List.getD_cons_succ] using hh⟩

/-- The exact all-face field-defined premise of inherited canonical X1, with
no hypotheses on the rational geometry or heights. -/
theorem canonical_field_defined (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat)
    (q : Nat) (hq : q<1797) : (fieldOf P H nu O N e0 q).isSome=true := by
  unfold fieldOf
  apply fieldWith_isSome
  obtain ⟨c,hc,hr,hreach⟩ := canonical_bridge_reach q hq
  exact ⟨c,hc,selected_propagate_complete P H N e0 (layoutOf P N e0) _ hr q hreach⟩

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonical_bridge_reach
#print axioms ConvexUnfolding.SectionJ.Registered.canonical_field_defined
