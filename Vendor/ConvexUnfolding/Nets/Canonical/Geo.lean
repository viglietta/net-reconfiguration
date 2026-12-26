module

public import ConvexUnfolding.Nets.Body.Interface
public import ConvexUnfolding.Development.MaskAdapter

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The non-overlap half `geo` of the target checker (FROZEN)

`MaskAdapter.check m mask` is, by its definition,
`checkMesh m && checkRoute m mask r && DeterministicTreeChecker.check (records m r)` with
`r = traversal m mask`. This module fixes the third conjunct as the non-overlap predicate
`geo` used by `Interface.CheckSpec` and `Interface.UbSpec`, exactly as recommended in
the design notes §3:

* `geoOf mesh x m := DeterministicTreeChecker.check (records (mesh x) (traversal (mesh x) m))`
  for an arbitrary mesh family `mesh : W → MaskAdapter.Mesh`;
* `geoData bodyData := geoOf (fun x => Interface.meshOf (bodyData x))`.

The binding name `CanB.geo` of the interface is `geoData (Con.bodyData Ext.coeffHeight)`;
it cannot be written down here because `Con.bodyData` and `Ext.coeffHeight` do not exist yet
(see the design notes). Every theorem of this component is stated for `geoOf mesh`
with `mesh` arbitrary, so the instantiation is a substitution.

Proved here: `check_split` (the definitional splitting of `MaskAdapter.check`) and its two
corollaries. Nothing geometric is proved here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Interface

/-- **The frozen body of `geo`.** The non-overlap (layout) half of `MaskAdapter.check`
for the mesh family `mesh`: the deterministic tree checker on the records of the
breadth-first traversal of the retained graph of `m`. -/
def geoOf (mesh : W → MaskAdapter.Mesh) (x m : W) : Bool :=
  DeterministicTreeChecker.check (MaskAdapter.records (mesh x) (MaskAdapter.traversal (mesh x) m))

/-- `geo` for a body-record family (`mesh x = meshOf (bodyData x)`). The interface's
`CanB.geo` is `geoData (Con.bodyData Ext.coeffHeight)`. -/
def geoData (bodyData : W → BinaryTarget.Data) : W → W → Bool :=
  geoOf (fun x => meshOf (bodyData x))

/-- `MaskAdapter.check` splits into mesh validity, the route (spanning-tree) half and `geo`. -/
theorem check_split (mesh : W → MaskAdapter.Mesh) (x m : W) :
    MaskAdapter.check (mesh x) m=
      (MaskAdapter.checkMesh (mesh x) &&
        MaskAdapter.checkRoute (mesh x) m (MaskAdapter.traversal (mesh x) m) && geoOf mesh x m) :=
  rfl

/-- On a mesh that passes `checkMesh`, `check` is the route half and `geo`. -/
theorem check_iff_route_geo (mesh : W → MaskAdapter.Mesh) (x m : W)
    (hm : MaskAdapter.checkMesh (mesh x)=true) :
    MaskAdapter.check (mesh x) m=true ↔
      MaskAdapter.checkRoute (mesh x) m (MaskAdapter.traversal (mesh x) m)=true ∧
        geoOf mesh x m=true := by
  rw [check_split, hm]
  simp

/-- An accepted mask passes `geo`. -/
theorem geo_of_check (mesh : W → MaskAdapter.Mesh) (x m : W)
    (h : MaskAdapter.check (mesh x) m=true) : geoOf mesh x m=true := by
  rw [check_split] at h
  simp only [Bool.and_eq_true] at h
  exact h.2

end ConvexUnfolding.SectionI.CanB
