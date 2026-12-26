module

public import ConvexUnfolding.Nets.Canonical.CanonicalViews

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Original full-face indices in canonical view records

The map composes original full-face indexing, the body's sorted indexing,
the component's face-list indexing, and the actual traversal inverse. Each
record's reference positions and heights use the same exact corner order.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation

noncomputable section

def fullViewRecord (x : W) (part : List Nat) (f : Nat) : Nat :=
  sourceToOrder (viewRoute x (canonicalA x part) (canonicalG x))
    ((canonicalA x part).idxOf (Ext.actIdx (srcN x) f))

theorem full_view_record_lt (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (part : List Nat) (hp : part ∈ parts x)
    (f : Nat) (hf : f ∈ part) : fullViewRecord x part f < (canonicalInput x part).length := by
  have hr := (canonical_view_valid x src hx part hp).2
  change RouteValid (bodyView x (canonicalA x part) (canonicalG x)).1
    (bodyView x (canonicalA x part) (canonicalG x)).2 (viewRoute x (canonicalA x part) (canonicalG x)) at hr
  have ha := List.idxOf_lt_length_of_mem (canonical_face_mem x part f hf)
  have ha' : (canonicalA x part).idxOf (Ext.actIdx (srcN x) f) <
      (bodyView x (canonicalA x part) (canonicalG x)).1.faces.length := by
    simpa only [bodyView, PropW.ViewValid.viewOf, List.length_map] using ha
  simpa only [canonicalInput, viewInput, records_length, fullViewRecord] using
    (hr.2.2.2.2.2.2.2.1 _ ha').1

theorem full_view_source (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (part : List Nat) (hp : part ∈ parts x)
    (f : Nat) (hf : f ∈ part) :
    viewSource x (canonicalA x part) (canonicalG x) (fullViewRecord x part f) = Ext.actIdx (srcN x) f := by
  have hr := (canonical_view_valid x src hx part hp).2
  change RouteValid (bodyView x (canonicalA x part) (canonicalG x)).1
    (bodyView x (canonicalA x part) (canonicalG x)).2 (viewRoute x (canonicalA x part) (canonicalG x)) at hr
  have ha := List.idxOf_lt_length_of_mem (canonical_face_mem x part f hf)
  have ha' : (canonicalA x part).idxOf (Ext.actIdx (srcN x) f) <
      (bodyView x (canonicalA x part) (canonicalG x)).1.faces.length := by
    simpa only [bodyView, PropW.ViewValid.viewOf, List.length_map] using ha
  have hs := (hr.2.2.2.2.2.2.2.1 _ ha').2
  change (visitAt (viewRoute x (canonicalA x part) (canonicalG x))
    (fullViewRecord x part f)).source = (canonicalA x part).idxOf (Ext.actIdx (srcN x) f) at hs
  change (canonicalA x part).getD (visitAt _ (fullViewRecord x part f)).source 0 = _
  rw [hs, PropW.ViewValid.getD_eq_getElem' _ _ _ ha, List.getElem_idxOf]

theorem full_view_record_injective (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (part : List Nat) (hp : part ∈ parts x)
    (f g : Nat) (hf : f ∈ part) (hg : g ∈ part)
    (he : fullViewRecord x part f = fullViewRecord x part g) : f = g := by
  have hs := congrArg (viewSource x (canonicalA x part) (canonicalG x)) he
  rw [full_view_source x src hx part hp f hf, full_view_source x src hx part hp g hg] at hs
  exact (PropW.BodyView.body_faces Ext.coeffHeight x src hx _ (Labels.mesh_from_data x src hx)).2.1
    f g ((canonical_part_range x part hp).1 f hf) ((canonical_part_range x part hp).1 g hg) hs

/-- Reference corner labels are the literal full-face labels in one exact order. -/
theorem full_view_record_order (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (part : List Nat) (hp : part ∈ parts x)
    (f : Nat) (hf : f ∈ part) :
    ∃ p : Order, ∀ k : Fin 3,
      viewLabel x (canonicalA x part) (canonicalG x) (fullViewRecord x part f) k =
        Labels.labelAt (CanB.FF (srcN x) f) (p.index k) := by
  have hs := full_view_source x src hx part hp f hf
  have hb := (PropW.BodyView.body_faces Ext.coeffHeight x src hx _ (Labels.mesh_from_data x src hx)).2.2.2
    f ((canonical_part_range x part hp).1 f hf)
  obtain ⟨p,hp'⟩ := Labels.sort_order (CanB.FF (srcN x) f)
  let v := visitAt (viewRoute x (canonicalA x part) (canonicalG x)) (fullViewRecord x part f)
  refine ⟨Labels.composeOrder p v.order, ?_⟩
  intro k
  change Strong.BodyFacets.labAt ((faceLabels (Labels.data x)).getD
    (viewSource x (canonicalA x part) (canonicalG x) (fullViewRecord x part f)) ⟨0,0,0⟩)
    (v.order.index k) = _
  rw [hs, hb, ← Ext.sortLabel_eq, Labels.composeOrder_index]
  exact hp' _

/-- Positions and heights inherit that same order from the same reference output. -/
theorem full_view_reference (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : SectionD.BinarySourceAssembly.Output)
    (part : List Nat) (hp : part ∈ parts x) (f : Nat) (hf : f ∈ part) :
    ∃ p : Order, ∀ k : Fin 3,
      viewPoint x (canonicalA x part) (canonicalG x) o (fullViewRecord x part f) k =
        Ext.refP o (Labels.labelAt (CanB.FF (srcN x) f) (p.index k)) ∧
      viewHeight x (canonicalA x part) (canonicalG x) o (fullViewRecord x part f) k =
        Ext.refH o (Labels.labelAt (CanB.FF (srcN x) f) (p.index k)) := by
  obtain ⟨p,hp'⟩ := full_view_record_order x src hx part hp f hf
  exact ⟨p, fun k => ⟨congrArg (Ext.refP o) (hp' k), congrArg (Ext.refH o) (hp' k)⟩⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.full_view_record_order
#print axioms ConvexUnfolding.SectionJ.Canonical.full_view_reference
