module

public import ConvexUnfolding.Nets.Canonical.PerturbGeometry
public import ConvexUnfolding.Nets.Canonical.PerturbFace
public import ConvexUnfolding.Nets.Canonical.PerturbBudgets

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Cap-strain and local-update bounds for actual selected heights

The reference output is held fixed. Its proved corner-height remainder
feeds the generic gradient and strain estimates on the canonical layout.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

set_option maxRecDepth 2000
set_option maxHeartbeats 100000

theorem canonical_cap_lip (H K : Nat → Rat) (q : Nat) (hgeom : geometryCheck q=true)
    (d : Rat)
    (hh : ∀ k : Fin 3,
      let v := Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k
      (lH H 1 (layoutOf CanB.footP 1 CanB.e0) v).abs≤5 ∧
      (lH K 1 (layoutOf CanB.footP 1 CanB.e0) v).abs≤5 ∧
      (lH H 1 (layoutOf CanB.footP 1 CanB.e0) v-lH K 1 (layoutOf CanB.footP 1 CanB.e0) v).abs≤d)
    (p : Q2) (hp : n1 p≤geometryBudget) :
    n1 (sub2 (capS CanB.footP H 1 (layoutOf CanB.footP 1 CanB.e0) q p)
      (capS CanB.footP K 1 (layoutOf CanB.footP 1 CanB.e0) q p))≤capError d := by
  exact cap_lip_coordinates CanB.footP H K 1 (layoutOf CanB.footP 1 CanB.e0) q
    (canonicalPoint q) geometryBudget d (canonicalPoint_actual q) hh
    (geometryCheck_edge q hgeom 0 1 (by decide) (by decide)).1
    (geometryCheck_edge q hgeom 0 2 (by decide) (by decide)).1
    (geometryCheck_area q hgeom) p hp


end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.canonical_cap_lip
