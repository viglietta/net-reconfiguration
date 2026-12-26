module

public import ConvexUnfolding.Nets.Labels.Endpoints
public import ConvexUnfolding.Nets.Strong.BodyFacets

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Labels and shared hinges of the concrete checker records

The record labels are read from the actual sorted facet table and the actual
traversal corner order. The point-table inverse recovers those labels from the
stored spatial corners. Checked hinge equalities therefore give equal labels,
which can be evaluated in the same reference output at any parameter.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.ConnectedDevelopment

noncomputable section

abbrev recordInput (x mask : W) : DeterministicTreeChecker.Input :=
  records (mesh x) (traversal (mesh x) mask)

/-- The actual input record's corner label, including its traversal permutation. -/
def recordLabel (x mask : W) (i : Nat) (k : Fin 3) : Nat :=
  let v := visitAt (traversal (mesh x) mask) i
  Strong.BodyFacets.labAt ((faceLabels (data x)).getD v.source ⟨0,0,0⟩) (v.order.index k)

theorem record_source_lt (x mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length) :
    (visitAt (traversal (mesh x) mask) i).source < (mesh x).faces.length :=
  (hr.2.2.2.2.2.2.1 i (by simpa only [recordInput, records_length] using hi)).1

theorem record_input_valid (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask)) :
    DeterministicTreeChecker.InputValid (recordInput x mask) :=
  records_valid _ _ _ (mesh_valid x src hx) hr

theorem record_count (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask)) :
    (recordInput x mask).length = 1798 + 2*srcN x := by
  have hlen := (PropW.BodyView.body_faces Ext.coeffHeight x src hx
    (mesh x) (mesh_from_data x src hx)).1
  rw [recordInput, records_length, hr.2.1, hlen]
  unfold Ext.nFaces
  omega

theorem record_label_lt (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length) (k : Fin 3) :
    recordLabel x mask i k < (points (data x)).length :=
  Strong.BodyFacets.labAt_lt (data x) (mesh x) (mesh_from_data x src hx)
    _ (record_source_lt x mask hr i hi) _

/-- Stored spatial corners are precisely the actual labelled points. -/
theorem record_corner (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length) (k : Fin 3) :
    spatialCorner (DeterministicTreeChecker.face (recordInput x mask) i) k =
      pointAt (points (data x)) (recordLabel x mask i k) := by
  have hi' : i < (traversal (mesh x) mask).length := by
    simpa only [recordInput, records_length] using hi
  rw [recordInput, face_record _ _ _ hi', spatialCorner_spatial]
  exact Strong.BodyFacets.corner_label (data x) (mesh x) (mesh_from_data x src hx)
    _ (record_source_lt x mask hr i hi) _

theorem record_label_of_corner (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi : i < (recordInput x mask).length) (k : Fin 3) :
    labelOfData (data x) (spatialCorner (DeterministicTreeChecker.face (recordInput x mask) i) k) =
      recordLabel x mask i k := by
  rw [record_corner x src hx mask hr i hi k]
  exact label_of_point (data x) (mesh x) (mesh_from_data x src hx)
    _ (record_label_lt x src hx mask hr i hi k)

/-- The child and parent use literally equal vertex labels on their common hinge. -/
theorem record_labels_glued (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hr : RouteValid (mesh x) mask (traversal (mesh x) mask))
    (i : Nat) (hi0 : 0 < i) (hi : i < (recordInput x mask).length) :
    recordLabel x mask i 0 = recordLabel x mask (DeterministicTreeChecker.parent (recordInput x mask) i)
      (DeterministicTreeChecker.left (recordInput x mask) i) ∧
    recordLabel x mask i 1 = recordLabel x mask (DeterministicTreeChecker.parent (recordInput x mask) i)
      (DeterministicTreeChecker.right (recordInput x mask) i) := by
  have hl := (record_input_valid x src hx mask hr).2.2 i hi0 hi
  have hp : DeterministicTreeChecker.parent (recordInput x mask) i < (recordInput x mask).length :=
    Nat.lt_trans hl.1 hi
  have h0 : spatialCorner (DeterministicTreeChecker.face (recordInput x mask) i) 0 =
      spatialCorner (DeterministicTreeChecker.face (recordInput x mask)
        (DeterministicTreeChecker.parent (recordInput x mask) i))
        (DeterministicTreeChecker.left (recordInput x mask) i) := hl.2.2.1
  have h1 : spatialCorner (DeterministicTreeChecker.face (recordInput x mask) i) 1 =
      spatialCorner (DeterministicTreeChecker.face (recordInput x mask)
        (DeterministicTreeChecker.parent (recordInput x mask) i))
        (DeterministicTreeChecker.right (recordInput x mask) i) := hl.2.2.2
  have e0 := congrArg (labelOfData (data x)) h0
  have e1 := congrArg (labelOfData (data x)) h1
  rw [record_label_of_corner x src hx mask hr i hi,
    record_label_of_corner x src hx mask hr _ hp] at e0 e1
  exact ⟨e0, e1⟩

end
end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.record_input_valid
#print axioms ConvexUnfolding.SectionJ.Labels.record_count
#print axioms ConvexUnfolding.SectionJ.Labels.record_corner
#print axioms ConvexUnfolding.SectionJ.Labels.record_labels_glued
