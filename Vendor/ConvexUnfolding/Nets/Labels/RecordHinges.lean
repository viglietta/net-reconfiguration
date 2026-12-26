module

public import ConvexUnfolding.Nets.Labels.LabelId
public import ConvexUnfolding.Nets.Labels.RecordLabels

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Distinct tree-corner labels and gluing on actual retained stars

The distinct-corner-label hypothesis of the inherited retained-hinge theorem
is discharged from the actual record areas and point labels. Combined with
the proved `LabelId`, any field glued on the accepted checker tree agrees at
both endpoints of every retained corrected disk-star edge. Field gluing
itself is an explicit geometric input to this final adapter.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.CT
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.TriangleSemantics

noncomputable section

theorem record_labels_distinct (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length) :
    recordLabel x mask i 0 ≠ recordLabel x mask i 1 ∧
    recordLabel x mask i 1 ≠ recordLabel x mask i 2 ∧
    recordLabel x mask i 0 ≠ recordLabel x mask i 2 := by
  have hc := Strong.BodyCorners.area_corners _ _
    ((record_input_valid x src hx mask hr).2.1 i hi).2
  have eqcorn : ∀ k l : Fin 3, recordLabel x mask i k = recordLabel x mask i l →
      spatialCorner (DeterministicTreeChecker.face (recordInput x mask) i) k =
        spatialCorner (DeterministicTreeChecker.face (recordInput x mask) i) l := by
    intro k l he
    rw [record_corner x src hx mask hr i hi k, record_corner x src hx mask hr i hi l, he]
  exact ⟨fun he => hc.1 (eqcorn 0 1 he), fun he => hc.2.2 (eqcorn 1 2 he),
    fun he => hc.2.1 (eqcorn 0 2 he)⟩

/-- `RT`'s inverse-point labels are the explicit stored record labels. -/
theorem labT_eq_recordLabel (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < trF (mesh x) mask) (k : Fin 3) :
    RT.labT (labelOfData (data x)) (mesh x) mask i k = recordLabel x mask i k :=
  record_label_of_corner x src hx mask hr i hi k

/-- The inherited retained-edge gluing theorem's distinct-label premise for the actual tree. -/
theorem tree_labels_distinct (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W) (hc : check (mesh x) mask = true)
    (i : Nat) (hi : i < trF (mesh x) mask) :
    RT.labT (labelOfData (data x)) (mesh x) mask i 0 ≠ RT.labT (labelOfData (data x)) (mesh x) mask i 1 ∧
    RT.labT (labelOfData (data x)) (mesh x) mask i 1 ≠ RT.labT (labelOfData (data x)) (mesh x) mask i 2 ∧
    RT.labT (labelOfData (data x)) (mesh x) mask i 0 ≠ RT.labT (labelOfData (data x)) (mesh x) mask i 2 := by
  have hr := (RT.valid_of_check (mesh x) mask hc).2
  rw [labT_eq_recordLabel x src hx mask hr i hi 0, labT_eq_recordLabel x src hx mask hr i hi 1,
    labT_eq_recordLabel x src hx mask hr i hi 2]
  exact record_labels_distinct x src hx mask hr i hi

/-- Actual retained-star gluing, with both label-identification premises discharged. -/
theorem body_star_glue (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (mask : W) (hc : check (mesh x) mask = true) (V : Nat → Fin 3 → Point Rat)
    (hG : FieldGlued (trF (mesh x) mask) (DeterministicTreeChecker.parent (trIn (mesh x) mask))
      (DeterministicTreeChecker.left (trIn (mesh x) mask))
      (DeterministicTreeChecker.right (trIn (mesh x) mask)) V)
    (S : List Nat) (hS : ∀ z ∈ S, ST.Dom (srcN x) z) :
    ∀ z ∈ S, ∀ w ∈ ST.nbAll (srcN x) z,
      ¬ MC.Kmask (srcN x) mask z w →
      uOf (RT.labT (labelOfData (data x)) (mesh x) mask) V
          (faceInTree x mask (ST.lfR (srcN x) z w)) z =
        uOf (RT.labT (labelOfData (data x)) (mesh x) mask) V
          (faceInTree x mask (ST.lfR (srcN x) w z)) z ∧
      uOf (RT.labT (labelOfData (data x)) (mesh x) mask) V
          (faceInTree x mask (ST.lfR (srcN x) z w)) w =
        uOf (RT.labT (labelOfData (data x)) (mesh x) mask) V
          (faceInTree x mask (ST.lfR (srcN x) w z)) w :=
  RT.glue_of_labels (srcN x) (mesh x) mask hc (labelOfData (data x)) V hG
    (tree_labels_distinct x src hx mask hc) _ S _ (label_id x src hx mask S hS)

end
end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.record_labels_distinct
#print axioms ConvexUnfolding.SectionJ.Labels.tree_labels_distinct
#print axioms ConvexUnfolding.SectionJ.Labels.body_star_glue
