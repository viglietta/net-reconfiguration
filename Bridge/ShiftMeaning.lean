import Bridge.ShiftTest
import Bridge.CrossMargin

namespace Bridge.Shift
open ConvexUnfolding SectionI SectionI.Ext SectionI.PropW SectionJ.Canonical SectionJ.Registered
open ConvexUnfolding.SectionJ.Canonical.X1F
open ConvexUnfolding.SectionJ.Canonical.Frac (Fr FrP)
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

theorem val_center : vq center = ((1:Rat)/2,SectionC.SourcePlacement.centerY) := by
  apply Prod.ext
  · exact val_half
  · change Frac.val (2^120+1,0,2^120*(2^120+2)-1) = _
    rw [Frac.val_eq_ratQ]
    decide +kernel

theorem val_mag (q : Fr) : Frac.val (magnitude q) = (Frac.val q).abs := by
  unfold magnitude
  rw [Frac.leb_eq, Frac.val_zero]
  split
  · rename_i h
    exact (Rat.abs_of_nonneg (of_decide_eq_true h)).symm
  · rename_i h
    have neg : Frac.val q ≤ 0 := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr h)
      grind
    rw [Frac.val_neg,← Rat.abs_neg,Rat.abs_of_nonneg (show 0 ≤ -(Frac.val q) by grind)]

def delta (c : ContactCode) (a : RowCode) :=
  dot2 (contactRow c a).2.2
    (sub2 (canonicalPoint c.1 a.2.1) ((1:Rat)/2,SectionC.SourcePlacement.centerY))

theorem val_direction (c : ContactCode) (a : RowCode) :
    Frac.val (direction c a) = delta c a := by
  unfold direction delta
  rw [val_dot2F,vq_axisF,vq_sub2F,vq_pointF,val_center]

def Dichotomy (R : RowPoly) (D : Rat) : Prop :=
  ReliefSelection.nu * (D.abs + (R.b0.abs + R.b1.abs + R.b2.abs)) ≤ R.K ∨
    (R.K = 0 ∧ R.b0 + R.b1 + R.b2 = D.abs)

theorem translate (r : RowF) (D : Fr)
    (ok : safe (KF r) D (bCoefF r.2.1 0) (bCoefF r.2.2.1 1) (bCoefF r.2.2.2.1 2) = true) :
    Dichotomy (valR r) (Frac.val D) := by
  simp only [safe,Bool.or_eq_true,Bool.and_eq_true,Frac.leb_eq,Frac.eqb_eq,
    decide_eq_true_eq,Frac.val_mul,val_nuW,Frac.val_add,val_mag,val_KF,val_bCoefF,Frac.val_zero] at ok
  exact ok

def poly (c : ContactCode) (a : RowCode) (s : Bool) :=
  signedPoly (contactCoefficients nominalSlots c a) s

theorem test_sound {c : ContactCode} {a : RowCode} (ok : test c a = true) :
    ∃ s, checkedSign (contactCoefficients nominalSlots c a) = some s ∧
      0 ≤ (poly c a s).K ∧ 1 / power 1391 ≤ (poly c a s).mLo ∧
      Dichotomy (poly c a s) (rowSign s * delta c a) := by
  unfold test at ok
  dsimp only at ok
  cases eq : checkedSignF (coefF VF c a) with
  | none => simp only [eq] at ok; contradiction
  | some s =>
    have sign := checkedSignF_eq _ _ (val_coefF c a)
    let r := signedPolyF (coefF VF c a) s
    have key : valR r = poly c a s := valR_signedPolyF _ _ (val_coefF c a) s
    rw [eq] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨lo,margin⟩,row⟩ := ok
    have absD : (rowSign s * delta c a).abs = (delta c a).abs := by
      cases s <;> simp [rowSign,Rat.neg_mul,Rat.one_mul,Rat.abs_neg]
    refine ⟨s,sign.symm.trans eq,?_,?_,?_⟩
    · rw [← key,← val_KF,← Frac.val_zero]
      exact of_decide_eq_true ((Frac.leb_eq _ _).symm ▸ lo)
    · rw [← key,← val_mLoF,← val_one,← val_powF,← Frac.val_div]
      rw [Frac.leb_eq] at margin
      exact of_decide_eq_true margin
    · have both := translate r (direction c a) row
      rw [key,val_direction] at both
      unfold Dichotomy
      rw [absD]
      exact both

theorem checked {i : Nat} (pass : check i = true) :
    nominalContactCheck (candFlatF i) = true ∧
    ((candFlatF i).2.2.1 ≠ 0 → ∀ a ∈ (candFlatF i).2.2.2, test (candFlatF i) a = true) := by
  unfold check at pass
  simp only [nominalContactCheckF2_eq,Bool.and_eq_true] at pass
  exact ⟨pass.1,fun h => List.all_eq_true.mp (by simpa only [ite_eq_right h] using pass.2)⟩

end
end Bridge.Shift
