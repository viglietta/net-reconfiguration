module

public import ConvexUnfolding.Nets.Canonical.WCoreBCheck0

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Certified comparisons for the touching W core

The low five bits name the separation axis and the side with matched
corners. The remaining fields index the positive packed rows, in units
of fifteen bits per corner comparison.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem w_profile_b (i : Nat) (h : i<363) : wCoreBCheck i=true := by
  by_cases h0 : i<350
  · exact List.all_eq_true.mp wCoreBChecked0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1 : i<363
  · exact List.all_eq_true.mp wCoreBChecked1 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  omega

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_b
