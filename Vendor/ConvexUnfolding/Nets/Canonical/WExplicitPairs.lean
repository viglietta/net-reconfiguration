module

public import ConvexUnfolding.Nets.Canonical.WPairSweep

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Recovering the admissible axes from the fixed W sweep

The witnesses retain the integer horizontal, vertical, or moving-edge axis
that certified the strictly separated pair. The same checked sweep bands
also specify the exact index for the residual touching pairs.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.IdentCore
open ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

def WExplicitPair (fc : Nat → Tri3) (ce : Nat → CoreE) (m a b : Nat) : Prop :=
  wStrict fc a b (0,-1) ∨ wStrict fc a b (1,0) ∨ wStrict fc a b (-1,0) ∨
  (∃ tag, tag<12 ∧ wStrict fc a b (wNearAxis fc a b (tag+2))) ∨
    ∃ h, h<m ∧ (((ce h).1=a ∧ (ce h).2.1=b) ∨ ((ce h).1=b ∧ (ce h).2.1=a))

end
end ConvexUnfolding.SectionJ.Canonical
