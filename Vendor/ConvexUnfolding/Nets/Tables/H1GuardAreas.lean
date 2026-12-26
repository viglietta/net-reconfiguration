module

public import ConvexUnfolding.Nets.Tables.H1EdgeSide
public import ConvexUnfolding.Nets.Tables.H1SignedFrame

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The two faces straddling the hub and the triangle made by its tested rays all
have area above the actual side reserve in the sign-corrected physical frame.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionI.Interface (W)

def h1GuardOrientation (j : Nat) : Rat :=
  let d := det2 (h1GuardU j) (h1GuardV j)
  d/d.abs

theorem h1_guard_orientation_unit (j : Nat) (hj : j<13) :
    h1GuardOrientation j=1 ∨ h1GuardOrientation j= -1 := by
  let d := det2 (h1GuardU j) (h1GuardV j)
  have hd : d≠0 := of_decide_eq_true (List.all_eq_true.mp h1GuardDetChecks j (List.mem_range.mpr hj))
  change d/d.abs=1 ∨ d/d.abs= -1
  by_cases h : 0≤d
  · exact Or.inl (by rw [Rat.abs_of_nonneg h,Rat.div_def,Rat.mul_inv_cancel _ hd])
  · right
    have hn : d≤0 := by grind only
    rw [Rat.abs_of_nonpos hn,Rat.div_def,Lean.Grind.Field.inv_neg]
    have := Rat.mul_inv_cancel _ hd
    grind

theorem h1_guard_orientation_det (j : Nat) (hj : j<13) :
    h1GuardOrientation j * det2 (h1GuardU j) (h1GuardV j)=(det2 (h1GuardU j) (h1GuardV j)).abs := by
  let d := det2 (h1GuardU j) (h1GuardV j)
  have hd : d≠0 := of_decide_eq_true (List.all_eq_true.mp h1GuardDetChecks j (List.mem_range.mpr hj))
  change (d/d.abs)*d=d.abs
  by_cases h : 0≤d
  · rw [Rat.abs_of_nonneg h,Rat.div_def,Rat.mul_inv_cancel _ hd,Rat.one_mul]
  · have hn : d≤0 := by grind only
    rw [Rat.abs_of_nonpos hn,Rat.div_def,Lean.Grind.Field.inv_neg]
    have := Rat.mul_inv_cancel _ hd
    grind

theorem h1_guard_area_value (p : Nat → Q2) (j : Nat) (hj : j<13)
    (hp : ∀ z, z<71 → p z=h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint z))
    (a b c : Nat) (ha : a<71) (hb : b<71) (hc : c<71) :
    let A := fun z => h1Signed (h1GuardOrientation j) (p z)
    orient (A a) (A b) (A c)=
      (det2 (h1GuardU j) (h1GuardV j)).abs*orient (h1TemplatePoint a) (h1TemplatePoint b) (h1TemplatePoint c) := by
  intro A
  rw [show orient (A a) (A b) (A c)=h1GuardOrientation j*orient (p a) (p b) (p c) from h1_signed_orient ..]
  change h1GuardOrientation j*det2 (sub2 (p b) (p a)) (sub2 (p c) (p a))=_
  rw [hp _ ha,hp _ hb,hp _ hc,h1_image_sub,h1_image_sub,h1_linear_det,←Rat.mul_assoc,h1_guard_orientation_det j hj]
  rfl

theorem h1_guard_face_area (p : Nat → Q2) (j : Nat) (hj : j<13)
    (hp : ∀ z, z<71 → p z=h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint z))
    (f : Nat × Nat × Nat) (hf : f∈templateFaces) :
    let A := fun z => h1Signed (h1GuardOrientation j) (p z)
    1/power 338 ≤ orient (A f.1) (A f.2.1) (A f.2.2) := by
  intro A
  have h := List.all_eq_true.mp h1FaceBudgets f hf
  simp only [h1FaceBudget,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,_⟩,_⟩,hpos⟩,_⟩,_⟩ := h
  have hlow := h1_reference_area_floor p j hj hp f hf
  have hu := h1_guard_orientation_unit j hj
  have ht : 0 ≤ orient (A f.1) (A f.2.1) (A f.2.2) := by
    rw [h1_guard_area_value p j hj hp _ _ _ ha hb hc]
    exact Rat.mul_nonneg Rat.abs_nonneg (Rat.le_of_lt hpos)
  have hh : (orient (A f.1) (A f.2.1) (A f.2.2)).abs=(orient (p f.1) (p f.2.1) (p f.2.2)).abs := by
    change (orient (h1Signed _ _) (h1Signed _ _) (h1Signed _ _)).abs=_
    rw [h1_signed_orient]
    rcases hu with h|h <;> rw [h] <;> simp [Rat.abs_neg,Rat.one_mul,Rat.neg_mul]
  rw [Rat.abs_of_nonneg ht] at hh
  rw [hh]
  exact hlow

theorem h1_hub_spoke_area (x : W) (p : Nat → Q2) (j : Nat) (hj : j<13)
    (hp : ∀ z, z<71 → p z=h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint z)) :
    let A := fun z => h1Signed (h1GuardOrientation j) (p z)
    TheoremT.sideGap x ≤ orient (A 3) (A 4) (A 14) := by
  intro A
  rw [h1_guard_area_value p j hj hp _ _ _ (by decide) (by decide) (by decide)]
  have hd : 1/4≤(det2 (h1GuardU j) (h1GuardV j)).abs := of_decide_eq_true
    (List.all_eq_true.mp h1_guard_det_lower j (List.mem_range.mpr hj))
  have ht : 1/power 50 ≤ orient (h1TemplatePoint 3) (h1TemplatePoint 4) (h1TemplatePoint 14) := by decide +kernel
  have hi := Rat.mul_le_mul_of_nonneg_right hd (Rat.le_trans (radius_nonneg _) ht)
  have hb := Rat.mul_le_mul_of_nonneg_left ht (by decide +kernel : (0:Rat)≤1/4)
  have hh : (1:Rat)/4*(1/power 50)=1/power 52 := by decide +kernel
  rw [hh] at hb
  have hgap : TheoremT.sideGap x ≤ 1/power (rowGapExponent (coeffHeight x)+coeffHeight x+1854) := Std.min_le_right ..
  have hpow : 52≤rowGapExponent (coeffHeight x)+coeffHeight x+1854 :=
    Nat.le_trans (by decide : 52≤1854) (Nat.le_add_left 1854 _)
  exact Rat.le_trans hgap (Rat.le_trans (radius_mono 52 _ hpow) (Rat.le_trans hb hi))

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_hub_spoke_area
