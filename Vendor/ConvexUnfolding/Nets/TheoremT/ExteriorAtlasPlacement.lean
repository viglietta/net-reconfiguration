module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFaces
public import ConvexUnfolding.Nets.TheoremT.ExteriorRimConstraint
public import ConvexUnfolding.Nets.TheoremT.ExteriorSideGap
public import ConvexUnfolding.Nets.TheoremT.ExteriorOrders
public import ConvexUnfolding.Nets.TheoremT.PortGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The placements of actual decoded exterior faces in the fixed atlas

There is one placement for all three corners of each face. The choice is
determined by the first lower rim in its component, or the original upper
placement. This also enforces the exceptional face/rim exclusion.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.ExteriorGrid

noncomputable section

theorem relative_image (j : Fin 7) (w : Nat) (hw : w<901) :
    scaledPoint latticeDen (footprintI j.val w)=imageQ j.val (fpPt w) := by
  unfold footprintI
  rw [imageI_exact]
  apply congrArg (imageQ j.val)
  change scaledPoint (footprintDen : Rat) (fpLook w)=fpPt w
  rw [fpLook_eq w (by have := vtab_length_ge; omega)]
  unfold scaledPoint fpPt
  rw [literal_den]

theorem face_slot (j : Fin 7) (f : Nat) (hf : f<1797) (h : j.val=6 ↔ f<561) (k : Fin 3) :
    slotValid j.val (Labels.labelAt (F0 f) k)=true := by
  have hh := face_labels_check f hf
  unfold faceLabelsCheck at hh
  rw [lkF] at hh
  by_cases hq : f<561
  · have hj := h.mpr hq
    simp only [hq,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    simp only [slotValid,hj,ite_true,decide_eq_true_eq]
    rcases SectionI.Fib.CP.fin3 k with rfl|rfl|rfl
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2
  · have hj : j.val≠6 := fun e => hq (h.mp e)
    have hlt : j.val<6 := by omega
    simp only [hq,ite_false,Bool.and_eq_true] at hh
    simp only [slotValid,hj,ite_false,decide_eq_true hlt,Bool.true_and]
    rcases SectionI.Fib.CP.fin3 k with rfl|rfl|rfl
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2

theorem slot_label_bound {j w : Nat} (h : slotValid j w=true) : w<901 := by
  unfold slotValid at h
  split at h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [lowerLabel,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    omega

theorem table_corner_placement (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f : Nat) (hf : f<1797) :
    ∃ j : Fin 7, (j.val=6 ↔ f<561) ∧ (j.val≠5 ∨ f≠1256) ∧
      ∀ k : Fin 3, slotValid j.val (Labels.labelAt (F0 f) k)=true ∧
        tableCorner P N e f k=scaledPoint latticeDen (footprintI j.val (Labels.labelAt (F0 f) k)) := by
  by_cases hq : f<561
  · let j : Fin 7 := 6
    have he : j.val=6 ↔ f<561 := ⟨fun _ => hq,fun _ => rfl⟩
    refine ⟨j,he,Or.inl (by decide),?_⟩
    intro k
    have hs := face_slot j f hf he k
    refine ⟨hs,?_⟩
    rw [relative_image j _ (slot_label_bound hs),←nominal_corner_table,
      upper_nominal_corner P N e f hq k,literal_corner P N hP f hf k]
    rfl
  · have hlow : f∈lowerList := by
      unfold lowerList
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hf,by unfold lowerV; simp; omega⟩
    obtain ⟨part,hpart,hfpart⟩ := lowerParts_cover N e hd f hlow
    have hj : ∃ j, j<6 ∧ partRim N part=rimEdge j ∧ (j≠5 ∨ f≠1256) := by
      by_cases he : f=1256
      · obtain ⟨j,hj,hr⟩ := first_rim_constraint N part (he ▸ hfpart)
        exact ⟨j,by omega,hr,Or.inl (by omega)⟩
      · obtain ⟨j,hj,hr⟩ := partRim_is_rim N part
        exact ⟨j,hj,hr,Or.inr he⟩
    obtain ⟨j,hj,hr,hex⟩ := hj
    let c : Fin 7 := ⟨j,by omega⟩
    have hc : c.val=6 ↔ f<561 := by change j=6 ↔ f<561; omega
    refine ⟨c,hc,hex,?_⟩
    obtain ⟨h1,h2,h3,h4⟩ := literal_rims ⟨j,hj⟩
    change fpPt (rimEdge j).1=rayStart j at h1
    change fpPt (rimEdge j).2=rayEnd j at h2
    change (rimEdge j).1<285 at h3
    change (rimEdge j).2<285 at h4
    have pa := hP (rimEdge j).1 (by omega)
    have pb := hP (rimEdge j).2 (by omega)
    rw [sourceShift_small N _ h3,h1] at pa
    rw [sourceShift_small N _ h4,h2] at pb
    intro k
    have hs := face_slot c f hf hc k
    refine ⟨hs,?_⟩
    rw [relative_image c _ (slot_label_bound hs),lower_table_corner P N e part hpart f hfpart k,
      literal_corner P N hP f hf k,hr,pa,pb]
    change rimMap j _=imageQ j _
    simp only [imageQ,show j≠6 by omega,ite_false]

#print axioms table_corner_placement
end
end ConvexUnfolding.SectionK.ExteriorAtlas
