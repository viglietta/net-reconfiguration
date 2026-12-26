module
public import ConvexUnfolding.Nets.Tables.HeightActual
public import ConvexUnfolding.Nets.Tables.H1GuardAffine00
public import ConvexUnfolding.Nets.Tables.H1GuardAffine01
public import ConvexUnfolding.Nets.Tables.H1GuardAffine02
public import ConvexUnfolding.Nets.Tables.H1GuardAffine03
public import ConvexUnfolding.Nets.Tables.H1GuardAffine04
public import ConvexUnfolding.Nets.Tables.H1GuardAffine05
public import ConvexUnfolding.Nets.Tables.H1GuardAffine06
public import ConvexUnfolding.Nets.Tables.H1GuardAffine07
public import ConvexUnfolding.Nets.Tables.H1GuardAffine08
public import ConvexUnfolding.Nets.Tables.H1GuardAffine09
public import ConvexUnfolding.Nets.Tables.H1GuardAffine10
public import ConvexUnfolding.Nets.Tables.H1GuardAffine11
public import ConvexUnfolding.Nets.Tables.H1GuardAffine12

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Actual guard affine identities, uniformly in the input
This module extracts the checked integer equalities. It evaluates no field.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob)
open ConvexUnfolding.SectionI.H1Cert (guardSpec)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)

theorem h1_guard_affine_check (j z : Nat) (hj : j<13) (hz : z<71) :
    h1GuardAffineCheck j z=true := by
  have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.all_eq_true.mp h1GuardAffine_00 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_01 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_02 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_03 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_04 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_05 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_06 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_07 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_08 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_09 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_10 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_11 z (List.mem_range.mpr hz)
  · exact List.all_eq_true.mp h1GuardAffine_12 z (List.mem_range.mpr hz)

theorem h1_guard_orientation_check (j : Nat) (hj : j<13) :
    h1GuardOrientationCheck j=true := by
  have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1GuardOrientation_00
  · exact h1GuardOrientation_01
  · exact h1GuardOrientation_02
  · exact h1GuardOrientation_03
  · exact h1GuardOrientation_04
  · exact h1GuardOrientation_05
  · exact h1GuardOrientation_06
  · exact h1GuardOrientation_07
  · exact h1GuardOrientation_08
  · exact h1GuardOrientation_09
  · exact h1GuardOrientation_10
  · exact h1GuardOrientation_11
  · exact h1GuardOrientation_12

set_option maxRecDepth 20000 in
theorem h1_guard_label_bound_check :
    (List.range 13).all (fun j => (List.range 71).all (fun z =>
      decide (guardVertex (guardSpec j) z<901)))=true := by decide +kernel

theorem h1_guard_vertex_lt (j z : Nat) (hj : j<13) (hz : z<71) :
    guardVertex (guardSpec j) z<901 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp h1_guard_label_bound_check j
    (List.mem_range.mpr hj)) z (List.mem_range.mpr hz)
  exact of_decide_eq_true h

def h1AffInt (z : Nat) (a b c : Int) : Int :=
  ((h1XYDen:Int)-(h1TemplateRow z).1-(h1TemplateRow z).2.1)*a+
    (h1TemplateRow z).1*b+(h1TemplateRow z).2.1*c

theorem h1_guard_table_facts (j z : Nat) (hj : j<13) (hz : z<71) :
    let g := guardSpec j
    let r := heightRecord (guardVertex g z)
    let a := heightRecord g.corners.1
    let b := heightRecord g.corners.2.1
    let c := heightRecord g.corners.2.2
    (h1XYDen:Int)*r.x.val=h1AffInt z a.x.val b.x.val c.x.val ∧
    (h1XYDen:Int)*r.y.val=h1AffInt z a.y.val b.y.val c.y.val ∧
    (h1XYDen:Int)*r.h0.val=h1AffInt z a.h0.val b.h0.val c.h0.val ∧
    (((2^h1GuardPower j*h1HDen:Nat):Int)*r.g.val=
      h1GuardSign j*(h1TemplateRow z).2.2*(glob.dh:Int)) ∧
    r.b0.val=0 ∧ r.b1.val=0 ∧ r.b2.val=0 ∧ (j<2 ∨ r.dm=0) := by
  have h := h1_guard_affine_check j z hj hz
  simp only [h1GuardAffineCheck,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,
    decide_eq_true_eq] at h
  have hlookup : h1FixedRecord = heightRecord := rfl
  simp only [hlookup] at h
  dsimp only [h1AffInt]
  grind only

theorem h1_guard_inactive_dm (j z : Nat) (hj : j<13) (hz : z<71) (ha : 2≤j) :
    (heightRecord (guardVertex (guardSpec j) z)).dm=0 := by
  have h := (h1_guard_table_facts j z hj hz).2.2.2.2.2.2.2
  omega

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_table_facts
#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_inactive_dm
