module

public import ConvexUnfolding.Nets.TheoremT.ActualReference
public import ConvexUnfolding.Nets.Labels.ForwardRoute

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# S6: bound forward reference data and strict analytic reserves
For every decoded satisfying forward input, the actual checker tree supplies
an unfolding and Corollary T, with the labelled reference geometry, heights,
and first-order field retained. No finite-row or pair-coverage assertion is
included in this analytic existence theorem.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.MaskAdapter

noncomputable section

/-- The literal side reserve used by the finite forward comparison lemmas. -/
def sideGap (x : W) : Rat := SectionI.Fib.FwdD.deltaRef
  (rowGapExponent (Ext.coeffHeight x)) (compressionBits (Ext.coeffHeight x))
  (Ext.coeffHeight x) (srcN x) (srcT x)

/-- The literal first-order reserve used by the finite forward comparison lemmas. -/
def rowGap (x : W) : Rat := SectionI.Fib.FwdN.muStar
  (rowGapExponent (Ext.coeffHeight x)) (compressionBits (Ext.coeffHeight x)) (srcN x) (srcT x)

/-- S6 for any valid route, including the actual forward route before acceptance. -/
theorem reference_data_of_route (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (mask : W) (hroute : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask)) :
    ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (C Γ : Rat),
      Fib.TDataRef x mask X Lay V C Γ ∧ C<sideGap x ∧ Γ<rowGap x := by
  let I := Labels.recordInput x mask
  let Rr := 16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N))
  let C := SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)
  let Γ := SectionI.Fib.CT.G Ext.coeffHeight x o
  obtain ⟨Bod,Lay,U,hB,hRef,hU,hT,hsg⟩ := raw_reference_data x src hx o hr mask hroute
  have hd : SectionI.Fib.CT.DevData (Labels.mesh x) mask Bod Lay U 4 C Γ := ⟨hB,hT⟩
  have hD := SectionI.Fib.FwdB2.tData2_of_devData (Labels.mesh x) mask Bod Lay U 4 C Γ hd (by decide) hsg
  have hc : I.length≤1798+2*srcN x := Nat.le_of_eq (Labels.record_count x src hx mask hroute)
  have hDL := body7_depth_bound Ext.coeffHeight x o I.length hc
  have hR0 : 0≤Rr := Rat.mul_nonneg (by decide) (power_nonneg _)
  have hGaps := thresholds_con7 Ext.coeffHeight x src hx o hr 4 Rr (I.length-1)
    (by decide) (by decide) hR0 (Rat.le_refl) hDL
  refine ⟨SectionI.Fib.CP.pX (SectionI.Fib.FwdB2.sgnP Lay) Bod,
    SectionI.Fib.CP.pX (SectionI.Fib.FwdB2.sgnP Lay) Lay,
    SectionI.Fib.CP.pV (SectionI.Fib.FwdB2.sgnP Lay) U,C,Γ,?_,hGaps.1,hGaps.2⟩
  exact ⟨hD,⟨o,Lay,U,hr,hRef,hU,rfl,rfl⟩⟩

/-- The complete forward analytic/reference existence contract at the concrete height. -/
theorem fwd_reference_spec : Fib.FwdRefSpec sideGap rowGap := by
  intro x src e σ β hf
  obtain ⟨hx,hd,hσ,hT,hβ⟩ := hf
  obtain ⟨o,hr,_⟩ := Con.construct_spec x src hx (compressionBits (Ext.coeffHeight x))
    (1/power (reliefExponent (Ext.coeffHeight x)))
  exact reference_data_of_route x src hx o hr (SectionI.Fib.FwdC.fwd (Labels.mesh x) x e σ β)
    (Labels.forward_route x src hx e σ β hd hσ hT hβ)

/-- Projection to the inherited analytic contract, when reference provenance is not needed. -/
theorem fwd_inherited_spec : SectionI.Fib.FwdB2.TFwdSpec2 Labels.mesh sideGap rowGap :=
  Fib.FwdRefSpec.to_inherited fwd_reference_spec

#print axioms reference_data_of_route
#print axioms fwd_reference_spec
#print axioms fwd_inherited_spec
end
end ConvexUnfolding.SectionJ.TheoremT
