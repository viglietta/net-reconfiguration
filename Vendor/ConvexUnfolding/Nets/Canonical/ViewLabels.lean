module

public import ConvexUnfolding.Nets.Canonical.Views
public import ConvexUnfolding.Nets.Labels.ReferenceRecords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual labels on open body views

The source map takes a traversal record through the view's actual face list
back into the same physical body. Its sorted labels are inverted by the body's
point table. Consequently both endpoints of every retained tree hinge have
the same original label, before any reference evaluation or choice of gauge.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment

noncomputable section

abbrev bodyView (x : W) (A : List Nat) (g : Edge → Bool) : Mesh × W :=
  PropW.ViewValid.viewOf (Labels.mesh x) A g

abbrev viewRoute (x : W) (A : List Nat) (g : Edge → Bool) :=
  traversal (bodyView x A g).1 (bodyView x A g).2

abbrev viewInput (x : W) (A : List Nat) (g : Edge → Bool) : DeterministicTreeChecker.Input :=
  records (bodyView x A g).1 (viewRoute x A g)

/-- The original body-face index of a view traversal record. -/
def viewSource (x : W) (A : List Nat) (g : Edge → Bool) (i : Nat) : Nat :=
  A.getD (visitAt (viewRoute x A g) i).source 0

/-- The actual sorted body label, including the view's traversal permutation. -/
def viewLabel (x : W) (A : List Nat) (g : Edge → Bool) (i : Nat) (k : Fin 3) : Nat :=
  Strong.BodyFacets.labAt ((faceLabels (Labels.data x)).getD (viewSource x A g i) ⟨0,0,0⟩)
    ((visitAt (viewRoute x A g) i).order.index k)

theorem view_input_valid (x : W) (A : List Nat) (g : Edge → Bool)
    (hm : MeshValid (bodyView x A g).1)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g)) :
    DeterministicTreeChecker.InputValid (viewInput x A g) :=
  records_valid _ _ _ hm hr

theorem view_count (x : W) (A : List Nat) (g : Edge → Bool)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g)) :
    (viewInput x A g).length = A.length := by
  rw [viewInput, records_length, hr.2.1]
  exact List.length_map _

theorem view_index_lt (x : W) (A : List Nat) (g : Edge → Bool)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) :
    (visitAt (viewRoute x A g) i).source < A.length := by
  have h := (hr.2.2.2.2.2.2.1 i (by simpa only [viewInput, records_length] using hi)).1
  simpa only [bodyView, PropW.ViewValid.viewOf, List.length_map] using h

theorem view_source_mem (x : W) (A : List Nat) (g : Edge → Bool)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) : viewSource x A g i ∈ A := by
  have h := view_index_lt x A g hr i hi
  rw [viewSource, PropW.ViewValid.getD_eq_getElem' _ _ _ h]
  exact List.getElem_mem h

theorem view_source_lt (x : W) (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) :
    viewSource x A g i < (Labels.mesh x).faces.length :=
  hA _ (view_source_mem x A g hr i hi)

theorem view_source_face (x : W) (A : List Nat) (g : Edge → Bool)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) :
    faceAt (bodyView x A g).1 (visitAt (viewRoute x A g) i).source =
      faceAt (Labels.mesh x) (viewSource x A g i) := by
  have h := view_index_lt x A g hr i hi
  rw [bodyView, PropW.ViewValid.faceAt_view _ _ _ _ h,
    viewSource, PropW.ViewValid.getD_eq_getElem' _ _ _ h]

theorem view_label_lt (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) (k : Fin 3) :
    viewLabel x A g i k < (points (Labels.data x)).length :=
  Strong.BodyFacets.labAt_lt (Labels.data x) (Labels.mesh x) (Labels.mesh_from_data x src hx)
    _ (view_source_lt x A g hA hr i hi) _

theorem view_corner (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) (k : Fin 3) :
    spatialCorner (DeterministicTreeChecker.face (viewInput x A g) i) k =
      pointAt (points (Labels.data x)) (viewLabel x A g i k) := by
  have hi' : i < (viewRoute x A g).length := by simpa only [viewInput, records_length] using hi
  rw [viewInput, face_record _ _ _ hi', spatialCorner_spatial, view_source_face x A g hr i hi]
  exact Strong.BodyFacets.corner_label (Labels.data x) (Labels.mesh x) (Labels.mesh_from_data x src hx)
    _ (view_source_lt x A g hA hr i hi) _

theorem view_label_of_corner (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi : i < (viewInput x A g).length) (k : Fin 3) :
    Labels.labelOfData (Labels.data x) (spatialCorner (DeterministicTreeChecker.face (viewInput x A g) i) k) =
      viewLabel x A g i k := by
  rw [view_corner x src hx A g hA hr i hi k]
  exact Labels.label_of_point (Labels.data x) (Labels.mesh x) (Labels.mesh_from_data x src hx)
    _ (view_label_lt x src hx A g hA hr i hi k)

/-- The view inherits literal label equality at both child-parent hinge endpoints. -/
theorem view_labels_glued (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (A : List Nat) (g : Edge → Bool)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hm : MeshValid (bodyView x A g).1)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi0 : 0 < i) (hi : i < (viewInput x A g).length) :
    viewLabel x A g i 0 = viewLabel x A g (DeterministicTreeChecker.parent (viewInput x A g) i)
      (DeterministicTreeChecker.left (viewInput x A g) i) ∧
    viewLabel x A g i 1 = viewLabel x A g (DeterministicTreeChecker.parent (viewInput x A g) i)
      (DeterministicTreeChecker.right (viewInput x A g) i) := by
  have hl := (view_input_valid x A g hm hr).2.2 i hi0 hi
  have hp := Nat.lt_trans hl.1 hi
  have h0 : spatialCorner (DeterministicTreeChecker.face (viewInput x A g) i) 0 =
      spatialCorner (DeterministicTreeChecker.face (viewInput x A g)
        (DeterministicTreeChecker.parent (viewInput x A g) i))
        (DeterministicTreeChecker.left (viewInput x A g) i) := hl.2.2.1
  have h1 : spatialCorner (DeterministicTreeChecker.face (viewInput x A g) i) 1 =
      spatialCorner (DeterministicTreeChecker.face (viewInput x A g)
        (DeterministicTreeChecker.parent (viewInput x A g) i))
        (DeterministicTreeChecker.right (viewInput x A g) i) := hl.2.2.2
  have e0 := congrArg (Labels.labelOfData (Labels.data x)) h0
  have e1 := congrArg (Labels.labelOfData (Labels.data x)) h1
  rw [view_label_of_corner x src hx A g hA hr i hi,
    view_label_of_corner x src hx A g hA hr _ hp] at e0 e1
  exact ⟨e0, e1⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.view_corner
#print axioms ConvexUnfolding.SectionJ.Canonical.view_labels_glued
