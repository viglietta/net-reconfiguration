module

public import ConvexUnfolding.Nets.Tables.HeightActual
public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The five W parameters of the selected reference output
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionJ.Registered

def wParameters (x : W) (o : SectionD.BinarySourceAssembly.Output) (p : Nat) : Rat :=
  if p=0 then (Con.boxPoint (srcN x) (srcT x)).1
  else if p=1 then (Con.boxPoint (srcN x) (srcT x)).2.1
  else if p=2 then (Con.boxPoint (srcN x) (srcT x)).2.2.1
  else if p=3 then 1/(srcT x:Rat) else if p=4 then Ext.refH o 285 else 0

theorem wParameters_fixed (x : W) (o : SectionD.BinarySourceAssembly.Output)
    (p : Nat) (hp : p<4) : wParameters x o p=inputParameters x p := by
  rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 by omega) with rfl|rfl|rfl|rfl <;> rfl

noncomputable def wOriginalLabel (x : W) (i : Nat) : Nat :=
  if PropW.Rows.labOf i=901 then 285 else SectionC.FixedGuardConstruction.sourceShift (srcN x) (PropW.Rows.labOf i)

end ConvexUnfolding.SectionJ.Canonical
