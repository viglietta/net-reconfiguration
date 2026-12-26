module

public import ConvexUnfolding.Nets.Labels.Layout
public import ConvexUnfolding.Nets.PropW.BodyView
public import ConvexUnfolding.Nets.Strong.StrongHypotheses

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Canonical assembly views of the concrete body

The canonical exterior's two components and their checker validity are inherited
finite combinatorial facts. Theorem V is discharged at `Ext.coeffHeight` here.
The remaining weak and strong geometric premises are stated explicitly as the
inherited `WGeom` and `WStrongGeom` predicates. This module does not prove either
of those analytic premises or canonical X1 acceptance.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface

noncomputable section

/-- The two explicit canonical components, with the actual input's source count. -/
abbrev parts (x : W) : List (List Nat) := PropW.LocalComb.partsN (srcN x)

/-- The component count, port assignments and retained forest are certified. -/
theorem canonical_comb (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) :
    PropW.WComb (srcN x) CanB.e0 (parts x) :=
  PropW.LocalComb.wcomb_valid x src hx

/-- Both canonical component meshes and their traversals are valid. -/
theorem canonical_view_valid (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (part : List Nat)
    (hp : part ∈ parts x) :
    PropW.WValid (Labels.mesh x) (srcN x) CanB.e0 part :=
  PropW.BodyView.wvalid_body Ext.coeffHeight Labels.body_valid x src hx part hp

/-- Weak canonical X2 reduces solely to geometry of the two explicit views. -/
theorem canonical_x2_of_geometry (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src)
    (hg : ∀ part, part ∈ parts x →
      PropW.WGeom (Labels.mesh x) (srcN x) CanB.e0 part) :
    Ext.x2 (Labels.mesh x) (srcN x) CanB.e0 = true :=
  PropW.x2_of_obligations _ _ _ (parts x) (canonical_comb x src hx)
    (fun part hp => ⟨canonical_view_valid x src hx part hp, hg part hp⟩)

/-- Strong canonical X2 reduces solely to the inherited pair certificates. -/
theorem canonical_x2Plus_of_geometry (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src)
    (hg : ∀ part, part ∈ parts x →
      Strong.Hyp.WStrongGeom (Labels.mesh x) (srcN x) CanB.e0 part) :
    Strong.Exterior.x2Plus (Labels.mesh x) (srcN x) CanB.e0 = true :=
  Strong.Hyp.x2Plus_of_obligations _ _ _ (parts x) (canonical_comb x src hx)
    (fun part hp => ⟨canonical_view_valid x src hx part hp, hg part hp⟩)

/-- The same strong pair certificates also discharge weak canonical X2. -/
theorem canonical_both_x2_of_strong (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src)
    (hg : ∀ part, part ∈ parts x →
      Strong.Hyp.WStrongGeom (Labels.mesh x) (srcN x) CanB.e0 part) :
    Ext.x2 (Labels.mesh x) (srcN x) CanB.e0 = true ∧
      Strong.Exterior.x2Plus (Labels.mesh x) (srcN x) CanB.e0 = true :=
  ⟨canonical_x2_of_geometry x src hx (fun part hp =>
      Strong.Hyp.wgeom_of_strong _ _ _ _ (hg part hp)),
    canonical_x2Plus_of_geometry x src hx hg⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_comb
#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_view_valid
#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_x2_of_geometry
#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_x2Plus_of_geometry
#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_both_x2_of_strong
