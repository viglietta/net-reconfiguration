module

public import ConvexUnfolding.Nets.Canonical.PerturbGeometry

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Error budgets for the selected-height perturbation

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

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def capError (d : Rat) : Rat := 320*geometryBudget^5*d
def localError (d : Rat) : Rat :=
  (2+3*geometryBudget*geometryBudget*(1+geometryBudget))*capError d

theorem capError_nonneg (d : Rat) (hd : 0≤d) : 0≤capError d := by
  have hb : 0≤geometryBudget := by have := geometryBudget_one; grind
  have hp : 0≤geometryBudget^5 := Rat.pow_nonneg hb
  unfold capError
  have hm := Rat.mul_nonneg hp hd
  grind

theorem localError_nonneg (d : Rat) (hd : 0≤d) : 0≤localError d := by
  have hb : 0≤geometryBudget := by have := geometryBudget_one; grind
  have hb2 := Rat.mul_nonneg hb hb
  have hb3 := Rat.mul_nonneg hb2 (show 0≤1+geometryBudget by grind)
  have hc := capError_nonneg d hd
  unfold localError
  exact Rat.mul_nonneg (by grind) hc


end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.localError_nonneg
