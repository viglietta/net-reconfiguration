module

public import ConvexUnfolding.Nets.Tables.H1TemplateGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Tighter enclosures for all 68 template curvature values. The strict reserve
on either side is used to accommodate arbitrary selected height profiles.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem h1TightChecked00 : (List.range' 3 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked01 : (List.range' 7 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked02 : (List.range' 11 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked03 : (List.range' 15 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked04 : (List.range' 19 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked05 : (List.range' 23 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked06 : (List.range' 27 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked07 : (List.range' 31 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked08 : (List.range' 35 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked09 : (List.range' 39 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked10 : (List.range' 43 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked11 : (List.range' 47 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked12 : (List.range' 51 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked13 : (List.range' 55 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked14 : (List.range' 59 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked15 : (List.range' 63 4).all h1TightCheck = true := by decide +kernel
theorem h1TightChecked16 : (List.range' 67 4).all h1TightCheck = true := by decide +kernel

theorem h1_tight_check (z : Nat) (hz0 : 3≤z) (hz1 : z<71) :
    h1TightCheck z=true := by
  have hc : z∈List.range' 3 4 ∨ z∈List.range' 7 4 ∨ z∈List.range' 11 4 ∨ z∈List.range' 15 4 ∨ z∈List.range' 19 4 ∨ z∈List.range' 23 4 ∨ z∈List.range' 27 4 ∨ z∈List.range' 31 4 ∨ z∈List.range' 35 4 ∨ z∈List.range' 39 4 ∨ z∈List.range' 43 4 ∨ z∈List.range' 47 4 ∨ z∈List.range' 51 4 ∨ z∈List.range' 55 4 ∨ z∈List.range' 59 4 ∨ z∈List.range' 63 4 ∨ z∈List.range' 67 4 := by
    simp only [List.mem_range'_1]
    omega
  rcases hc with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16
  · exact List.all_eq_true.mp h1TightChecked00 z h0
  · exact List.all_eq_true.mp h1TightChecked01 z h1
  · exact List.all_eq_true.mp h1TightChecked02 z h2
  · exact List.all_eq_true.mp h1TightChecked03 z h3
  · exact List.all_eq_true.mp h1TightChecked04 z h4
  · exact List.all_eq_true.mp h1TightChecked05 z h5
  · exact List.all_eq_true.mp h1TightChecked06 z h6
  · exact List.all_eq_true.mp h1TightChecked07 z h7
  · exact List.all_eq_true.mp h1TightChecked08 z h8
  · exact List.all_eq_true.mp h1TightChecked09 z h9
  · exact List.all_eq_true.mp h1TightChecked10 z h10
  · exact List.all_eq_true.mp h1TightChecked11 z h11
  · exact List.all_eq_true.mp h1TightChecked12 z h12
  · exact List.all_eq_true.mp h1TightChecked13 z h13
  · exact List.all_eq_true.mp h1TightChecked14 z h14
  · exact List.all_eq_true.mp h1TightChecked15 z h15
  · exact List.all_eq_true.mp h1TightChecked16 z h16

theorem h1_tight_bounds (z : Nat) (hz0 : 3≤z) (hz1 : z<71) :
    h1CurvLower z+1/(2:Rat)^1100≤h1TemplateCurvature z ∧ h1TemplateCurvature z≤h1CurvUpper z-1/(2:Rat)^1100 := by
  have h := h1_tight_check z hz0 hz1
  simpa only [h1TightCheck,Bool.and_eq_true,decide_eq_true_eq] using h

end ConvexUnfolding.SectionJ.Registered
