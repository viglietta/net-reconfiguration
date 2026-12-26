module

public import ConvexUnfolding.Nets.Tables.H1EdgeReserve
public import ConvexUnfolding.Nets.PropW.FaceAlgebra

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Four sides of the two triangles at a fired cut edge. Each tested determinant
is a triangle area multiplied by λ or 1−λ, and both exceed the schedule side
reserve, uniformly on either surface.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionI.H1Cert (templateFaces)
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionB.FiniteSchedule

theorem h1_reference_area_floor (P : Nat → Q2) (j : Nat) (hj : j<13)
    (hP : ∀ z, z<71 → P z=h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint z))
    (f : Nat × Nat × Nat) (hf : f∈templateFaces) :
    1/power 338 ≤ (det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1))).abs := by
  have hb := List.all_eq_true.mp h1FaceBudgets f hf
  simp only [h1FaceBudget,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,_⟩,_⟩,hp⟩,hi⟩,_⟩ := hb
  let t := det2 (sub2 (h1TemplatePoint f.2.1) (h1TemplatePoint f.1))
    (sub2 (h1TemplatePoint f.2.2) (h1TemplatePoint f.1))
  let d := (det2 (h1GuardU j) (h1GuardV j)).abs
  have hp' : 0<t := hp
  have hh : t⁻¹≤power 336 := by
    change t⁻¹.abs ≤ power 336 at hi
    simpa only [Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp'))] using hi
  have i1 := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt hp')
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp')] at i1
  have ht : 1/power 336 ≤ t := by
    apply Rat.le_of_mul_le_mul_right _ (power_pos 336)
    rw [Rat.div_mul_cancel (power_ne_zero 336)]
    simpa only [Rat.mul_comm] using i1
  have hd : 1/4≤d := of_decide_eq_true
    (List.all_eq_true.mp h1_guard_det_lower j (List.mem_range.mpr hj))
  have h1 := Rat.mul_le_mul_of_nonneg_left ht (by decide +kernel : (0 : Rat)≤1/4)
  have h2 := Rat.mul_le_mul_of_nonneg_right hd (Rat.le_of_lt hp')
  have h3 : (1:Rat)/power 338=(1/4)*(1/power 336) := by decide +kernel
  rw [hP _ hb,hP _ ha,hP _ hc,h1_image_sub,h1_image_sub,h1_linear_det]
  change 1/power 338 ≤ (det2 (h1GuardU j) (h1GuardV j)*t).abs
  rw [PropW.abs_mul_nonneg_right _ t (Rat.le_of_lt hp'),h3]
  exact Rat.le_trans h1 h2

theorem h1_edge_side_reserve (x : W) (A : Rat) (hA : 1/power 338 ≤ A) :
    TheoremT.sideGap x ≤ h1EdgeLambda*A ∧ TheoremT.sideGap x ≤ (1-h1EdgeLambda)*A := by
  have hgap : TheoremT.sideGap x ≤ 1/power (rowGapExponent (coeffHeight x)+coeffHeight x+1854) :=
    Std.min_le_right ..
  have he := radius_mono 798 (rowGapExponent (coeffHeight x)+coeffHeight x+1854) (by omega)
  have hg : TheoremT.sideGap x ≤ 1/power 798 := Rat.le_trans hgap he
  have h0 := h1_edge_lambda_unit.1
  have hn : (0:Rat)≤A := Rat.le_trans (radius_nonneg 338) hA
  have hmid := Rat.mul_le_mul_of_nonneg_left hA (Rat.le_of_lt h0)
  have hstep : h1EdgeLambda*(1/power 338)=1/power 798 := by decide +kernel
  rw [hstep] at hmid
  have hle := Rat.le_trans hg hmid
  exact ⟨hle,Rat.le_trans hle (Rat.mul_le_mul_of_nonneg_right
    (by decide +kernel : h1EdgeLambda≤1-h1EdgeLambda) hn)⟩

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_reference_area_floor
#print axioms ConvexUnfolding.SectionJ.Registered.h1_edge_side_reserve
