module

public import ConvexUnfolding.Nets.Canonical.WSweepB
public import ConvexUnfolding.Nets.Canonical.WPairCoverageA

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

theorem w_explicit_a (a b : Nat) (ha : a<1750) (hb : b<1750) (hne : a≠b) :
    WExplicitPair fcA coreA 21839 a b ∨ WExplicitPair fcA coreA 21839 b a :=
  w_sweep_axes fcA FastSweep.sweep coreA 1750 21839 (fun i hi => (wSweepA_certificate i hi).1)
    (fun i hi => (wSweepA_certificate i hi).2) a b ha hb hne


end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_explicit_a
#print axioms ConvexUnfolding.SectionJ.Canonical.w_explicit_b
