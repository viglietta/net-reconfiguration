module

public import ConvexUnfolding.Nets.TheoremT.PortHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Decoded exterior coverage for the literal propagation selector
The original decoder's three-component coverage is transported to the
unchanged selected hinge list and its actual propagation algorithm.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

/-- Undirected adjacency in the exact reflected model's hinge list. -/
def ModelAdj (P : Nat → Q2) (N : Nat) (e : W) (f g : Nat) : Prop :=
  ∃ h, h∈selectedHinges N e (layoutOf P N e) ∧ Joins (h.1,h.2.1) f g

theorem selectedHinges_of_index (N : Nat) (e : W) (L : LayoutState) (x : Nat)
    (hx : x<2697) (hb : bit e x=true) (hnp : isPortB (E0 x)=false) :
    ((I0 x).1,(I0 x).2,X1H.hingeLab N e L x)∈selectedHinges N e L := by
  rw [X1H.selectedHinges_eq,List.mem_mergeSort]
  apply List.mem_map.mpr
  refine ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr hx,?_⟩,rfl⟩
  simp only [hb,hnp,Bool.not_false,Bool.and_self]

theorem adjOf_hinge_left (sel : List (Nat × Nat × (Nat × Nat)))
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈sel) :
    (h.2.1,h.2.2.1,h.2.2.2)∈adjOf sel h.1 := by
  unfold adjOf
  exact List.mem_filterMap.mpr ⟨h,hm,by simp⟩

theorem adjOf_hinge_right (sel : List (Nat × Nat × (Nat × Nat)))
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈sel) :
    (h.1,h.2.2.1,h.2.2.2)∈adjOf sel h.2.1 := by
  unfold adjOf
  refine List.mem_filterMap.mpr ⟨h,hm,?_⟩
  by_cases hh : h.1=h.2.1
  · simp [hh]
  · simp [hh]

theorem modelReach_selReach (P : Nat → Q2) (N : Nat) (e : W) (r q : Nat)
    (hr : Reach (ModelAdj P N e) r q) :
    SelReach (selectedHinges N e (layoutOf P N e)) r q := by
  induction hr with
  | refl => exact .root
  | @step f g hp hg ih =>
    obtain ⟨h,hm,hj⟩ := hg
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .step ih (adjOf_hinge_left _ h hm)
    · exact .step ih (adjOf_hinge_right _ h hm)

theorem innerAdj_modelAdj (P : Nat → Q2) (N : Nat) (e : W) (f g : Nat)
    (hg : InnerAdj 2697 (extEnds N) (port N) e f g) :
    ModelAdj P N e (f-(2*N+1)) (g-(2*N+1)) := by
  obtain ⟨x,hx,hb,hp,hj⟩ := hg
  have hnp := nonport_of_ne N x hx hp
  rw [extEnds_nonport N x hx hnp] at hj
  refine ⟨((I0 x).1,(I0 x).2,X1H.hingeLab N e (layoutOf P N e) x),
    selectedHinges_of_index N e _ x hx hb hnp,?_⟩
  rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨by simp,by simp⟩
  · exact Or.inr ⟨by simp,by simp⟩

/-- Every decoded exterior face is in one of the three port-root components. -/
theorem decoded_model_reach (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    ∃ i, i<3 ∧ Reach (ModelAdj P N e) (bridgeFace i) q := by
  obtain ⟨_,_,_,comp,_,_,hcomp⟩ := decode_sound N hN e hd
  obtain ⟨hi,hr⟩ := hcomp (q+(2*N+1)) (by omega) (by omega)
  refine ⟨comp (q+(2*N+1)),hi,?_⟩
  have him := reach_image (fun f => f-(2*N+1))
    (fun f g h => Or.inl (innerAdj_modelAdj P N e f g h)) hr
  rw [portOuter_eq N hN _ hi] at him
  simpa only [Nat.add_sub_cancel,bridgeFace] using him

/-- The inherited selector has a defined component at every decoded face. -/
theorem decoded_selector_coverage (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N)
    (e : W) (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    ∃ i, i<3 ∧
      ((propagate P H N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))
        (bridgeFace i)).getD q none).isSome=true := by
  obtain ⟨i,hi,hr⟩ := decoded_model_reach P N hN e hd q hq
  refine ⟨i,hi,?_⟩
  exact propagate_reach P H N _ _ _ (selectedHinges_faces N e _)
    (Nat.lt_trans (port_faces_upper i hi) (by decide)) q (modelReach_selReach P N e _ q hr)

#print axioms decoded_model_reach
#print axioms decoded_selector_coverage
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
