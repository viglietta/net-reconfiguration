module

public import ConvexUnfolding.Nets.Canonical.SourceRounding
public import ConvexUnfolding.Nets.Fibers.ScoreSrcPos

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# W4's source parameter is the height of the same reference output

For a supplied successful reference output, its label285 is exactly the
first literal source sample. Its positive height squared divided by the
fixed birth factor satisfies the inherited source-curvature WWindow.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.SourceWindow

open ConvexUnfolding.SectionC ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface

theorem reference_first_height (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    Ext.refH o 285=firstHeight o.compiled.target
      (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights := by
  have hro : referenceOf Con.relief x (SectionB.FiniteSchedule.compressionBits (H x))
      (1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))=some o := hr
  obtain ⟨_,_,_,_,hN,_,_,_,_⟩ := Con.source_link x src hx _ _ o hro
  have hp := Fib.SPos.refPoint_source H x src hx o hr 0 hN
  change (Con.refPoint o 285).z=_
  rw [hp]
  rfl

/-- The actual source-window obligation, with no free window premise and no
independently chosen output. This is uniform in the coefficient schedule. -/
theorem reference_window (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    0<Ext.refH o 285 ∧
      PropW.WWindow (srcT x) (Ext.refH o 285*Ext.refH o 285/PropW.Rows.csC) := by
  have hro : referenceOf Con.relief x (SectionB.FiniteSchedule.compressionBits (H x))
      (1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))=some o := hr
  obtain ⟨_,hTx,_,_,hN,_,hs,hT,_⟩ := Con.source_link x src hx _ _ o hro
  have h := firstHeight_window o.compiled.target (SectionB.FiniteSchedule.compressionBits (H x))
    o.compiled.weights hN hT hs
  rw [←reference_first_height H x src hx o hr,hTx] at h
  exact h

theorem reference_square (o : SectionD.BinarySourceAssembly.Output) :
    Ext.refH o 285*Ext.refH o 285=PropW.Rows.csC*
      (Ext.refH o 285*Ext.refH o 285/PropW.Rows.csC) := by
  have hne : PropW.Rows.csC≠0 := by have := source_factor_pos; grind
  have hc := Rat.mul_inv_cancel _ hne
  rw [Rat.div_def]
  grind

end ConvexUnfolding.SectionJ.Canonical.SourceWindow

#print axioms ConvexUnfolding.SectionJ.Canonical.SourceWindow.reference_window
#print axioms ConvexUnfolding.SectionJ.Canonical.SourceWindow.reference_square
