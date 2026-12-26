import Bridge.EmitFixedValue

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward
open ConvexUnfolding SectionI SectionI.Ext SectionI.PropW
open SectionJ SectionJ.Canonical SectionJ.Canonical.Perturb SectionJ.Registered
open SectionC.DyadicBounds SectionH.FixedSupport SectionH.FixedSupport.Cert
open SingleCut Chain.Cuts
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
variable {n : Nat} (I : Instance n) (H : Nat)

def parameters (I : Instance n) :=
  FixedReference.slot (FixedReference.J I) (Padded.T I.problem)

theorem perturbed : Perturbed (height I H) (parameters I)
    (heightError (Padded.count I.problem) (Padded.T I.problem)) := by
  have h := heightError_bounds (Padded.count I.problem) (Padded.T I.problem)
    (LoadScale.positive _ _ _)
  refine ⟨h.1,h.2.1,?_⟩
  intro q hq l v
  let i := Labels.labelAt (SectionH.CountingExterior.ExteriorMesh.F0 q) l
  have hi : i < 901 := (fixed_face_support q hq i (TheoremT.labelAt_mem _ l)).1
  have hi' : Con.RefSem.unshift 1 (lorig 1 (layoutOf CanB.footP 1 CanB.e0) v) = i :=
    table_corner_unshift CanB.footP 1 CanB.e0 q hq l
  have a : lH (height I H) 1 (layoutOf CanB.footP 1 CanB.e0) v =
      fixedHeights (Padded.count I.problem) H I i := by
    unfold lH height
    rw [← hi']
    rfl
  have b : lH (baseHeight 1 (parameters I)) 1 (layoutOf CanB.footP 1 CanB.e0) v =
      recordBaseHeight glob (heightRecord i) (parameters I) := by
    unfold lH baseHeight
    rw [hi']
  rw [a,b]
  exact fixed_error I H i hi _ (fun _ _ => rfl)

def slotAt (t : Nat → Rat) (i l : Nat) :=
  sumPoint 9 (fun s => scale2 (slotWeight t s) (nominalSlots s i l))

theorem vertex_error (i : Nat) (hi : i < 1797) (l : Fin 3) :
    n1 (sub2 (nominalValue CanB.footP (height I H) nuC circumC 1 CanB.e0 i l.val)
      (slotAt (parameters I) i l.val)) ≤
      valueError (heightError (Padded.count I.problem) (Padded.T I.problem)) := by
  have h := modified_value_base_from_recurrences CanonicalData.candidateField
    candidate_actual_roots canonical_candidate_recurrences (perturbed I H) geometry_checked i hi l
  rw [canonical_candidate_valueOf_slots _ _ _ i hi l] at h
  exact h

theorem slots_error (c : ContactCode) (hc : c ∈ CanB.candFlat)
    (r : RowCode) (hr : r ∈ c.2.2.2) :
    (rowValue CanB.footP (height I H) nuC circumC 1 CanB.e0 c.2.1 c.1 (contactRow c r) -
      slotRowValue (contactCoefficients nominalSlots c r) (parameters I)).abs ≤
        7*radius 40000 / ((Padded.T I.problem:Rat)*Padded.T I.problem) := by
  obtain ⟨hi,hj⟩ := contact_face_bounds c hc
  obtain ⟨a,b,_⟩ := contact_row_bounds c hc r hr
  have hrow := row_value_error _ _ _ _ _ _ _ (contact_axis_bound c hc r hr)
    (vertex_error I H _ hi ⟨r.2.1,b⟩) (vertex_error I H _ hj ⟨r.1,a⟩)
  have hT : 1 ≤ Padded.T I.problem := LoadScale.positive _ _ _
  have hb := row_budget _ (heightError_bounds (Padded.count I.problem) _ hT).1
  have e : slotRowValue (contactCoefficients nominalSlots c r) (parameters I) =
      det2 (contactRow c r).2.2 (sub2 (slotAt (parameters I) c.1 r.2.1)
        (slotAt (parameters I) c.2.1 r.1)) :=
    (row_from_vertex_slots nominalSlots _ c.2.1 c.1 (contactRow c r)).symm
  rw [e]
  exact Rat.le_trans (Rat.le_trans hrow hb) (height_remainder _ _ hT)

end
end Bridge.Forward
