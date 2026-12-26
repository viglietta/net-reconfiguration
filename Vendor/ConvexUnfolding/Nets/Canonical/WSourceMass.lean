module

public import ConvexUnfolding.Nets.Canonical.RowWitness
public import ConvexUnfolding.Nets.Canonical.SourceRounding

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-mass coefficients in the canonical W table

The last eta and virtual mantissas are bounds on the coefficient of
`W = hₐ² / csC`. The inherited run uses `hₐ²` in slot 10. Converting the
mantissa on this slot supplies the bound used by `row_lower`. The resulting
polynomial has the original mantissa as its coefficient of `W`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

def heightSlotLower (L : Nat → Rat) (s : Nat) : Rat :=
  if s=10 then L 10/csC else L s

def massRowPoly (L : Nat → Rat) : RowPoly := ⟨L 0,L 6,L 7,L 8,L 9,L 10⟩

theorem loPoly_heightSlotLower (L : Nat → Rat) : loPoly (heightSlotLower L)=massRowPoly L := by
  have hc : csC≠0 := Rat.ne_of_gt SourceWindow.source_factor_pos
  change (⟨L 0,L 6,L 7,L 8,L 9,csC*(L 10/csC)⟩ : RowPoly)=massRowPoly L
  rw [Rat.mul_comm csC, Rat.div_mul_cancel hc]
  rfl

/-- Evaluating in source mass and evaluating in source height squared agree exactly. -/
theorem massRowPoly_eval (L θ : Nat → Rat) :
    (massRowPoly L).eval (θ 0) (θ 1) (θ 2) (θ 3) (θ 4*θ 4/csC)=
      heightSlotLower L 0+θ 0*θ 0*heightSlotLower L 6+θ 1*θ 1*heightSlotLower L 7+
      θ 2*θ 2*heightSlotLower L 8+θ 3*θ 3*heightSlotLower L 9+θ 4*θ 4*heightSlotLower L 10 := by
  rw [←loPoly_heightSlotLower]
  exact loPoly_eval _ θ (Rat.ne_of_gt SourceWindow.source_factor_pos)

/-- Slot tests for the converted mantissas bound the row of the actual height run. -/
theorem mass_row_lower (fc : Nat → Tri3) (ss : List Step) (hss : stepsOK fc ss=true)
    (c : Nat) (L : Nat → Rat) (θ : Nat → Rat)
    (h : ∀ s, s<11 → slotTest s (rowC fc (slotF fc ss s) c) (heightSlotLower L s)=true) :
    (massRowPoly L).eval (θ 0) (θ 1) (θ 2) (θ 3) (θ 4*θ 4/csC)≤
      rowC fc (fieldAt fc ss (hgt θ)) c := by
  rw [massRowPoly_eval]
  exact row_lower fc ss hss c (heightSlotLower L) h θ

theorem mass_virtual_lower (fc : Nat → Tri3) (ss : List Step) (hss : stepsOK fc ss=true)
    (v : VRow) (L : Nat → Rat) (θ : Nat → Rat)
    (h : ∀ s, s<11 → slotTest s (vrC (slotF fc ss s) v) (heightSlotLower L s)=true) :
    (massRowPoly L).eval (θ 0) (θ 1) (θ 2) (θ 3) (θ 4*θ 4/csC)≤
      vrC (fieldAt fc ss (hgt θ)) v := by
  rw [massRowPoly_eval]
  exact vrow_lower fc ss hss v (heightSlotLower L) h θ

def boundedMassVirtualTest (U : Nat → Nat → Point Rat) (n : Nat) (v : VRow) : Bool :=
  decide (v.1<n) && decide (v.2.1<n) && decide (v.2.2.1<3) && decide (v.2.2.2.1<3) &&
    slotTest 10 (vrC U v) (heightSlotLower (vrLo v) 10)

theorem boundedMassVirtualTest_transfer (U V : Nat → Nat → Point Rat) (n : Nat) (v : VRow)
    (he : ∀ h k, h<n → k<3 → V h k=U h k) (hv : boundedMassVirtualTest U n v=true) :
    slotTest 10 (vrC V v) (heightSlotLower (vrLo v) 10)=true := by
  simp only [boundedMassVirtualTest,Bool.and_eq_true,decide_eq_true_eq] at hv
  rw [vrC_congr_bounded V U n v hv.1.1.1.1 hv.1.1.1.2 hv.1.1.2 hv.1.2 he]
  exact hv.2

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.mass_row_lower
#print axioms ConvexUnfolding.SectionJ.Canonical.mass_virtual_lower
