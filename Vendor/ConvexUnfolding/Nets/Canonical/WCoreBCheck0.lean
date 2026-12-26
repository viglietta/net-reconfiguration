module

public import ConvexUnfolding.Nets.Canonical.WCoreBData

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

theorem wCoreBChecked0 : (List.range' 0 350).all wCoreBCheck=true := by decide +kernel

theorem wCoreBChecked1 : (List.range' 350 13).all wCoreBCheck=true := by decide +kernel


end
end ConvexUnfolding.SectionJ.Canonical
