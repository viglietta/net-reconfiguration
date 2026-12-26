module
public import ConvexUnfolding.Nets.Fibers.FwdNum
public import ConvexUnfolding.Nets.Fibers.SourcePlacementFacts
public import ConvexUnfolding.Nets.TheoremT.Numeric

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The physical row margin for a root projection and a chain doublet

The root keeps one quarter of the minimum curvature. At the lower vertex
of a chain doublet the gap also contains its positive column spacing.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionC.SourcePlacementInputs ConvexUnfolding.SectionC.SourceCurvatureMargin
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.TheoremT

theorem quarter_mass_paid (J L N T : Nat) (ht : 0<T) : FwdN.muStar J L N T≤halfMass T/4 := by
  have hp := Rat.natCast_pos.mpr ht
  have h1 : (1:Rat)≤T := by exact_mod_cast ht
  have hc : (8:Rat)*(2:Rat)^600≤power 1837 := by decide +kernel
  have hs := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (power_pos 1837))
  have hh := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hc (by simpa using hs)) (Rat.le_of_lt hp)
  have hd : (0:Rat)<8*(2:Rat)^600*(T:Rat) := Rat.mul_pos (by decide +kernel) hp
  have hi := one_div_anti _ _ hd hh
  have lim : FwdN.muStar J L N T≤1/(power 1837*((T:Rat)*(T:Rat))) :=
    Rat.le_trans (show FwdN.muStar J L N T≤_ from Std.min_le_right) Std.min_le_right
  apply Rat.le_trans lim
  unfold halfMass nu
  rw [Rat.mul_assoc] at hi
  simp only [Rat.div_def,Rat.inv_mul_rev] at hi ⊢
  grind

theorem doublet_paid (J L N T i : Nat) (hn : 0<N) (ht : 0<T) (hi : i+1<N)
    (κ : Rat) (hk : halfMass T<κ) :
    FwdN.muStar J L N T≤κ*literalSourceY N T L (i+1)*
      (literalSourceY N T L i-literalSourceY N T L (i+1)) := by
  have ht' := Rat.natCast_pos.mpr ht
  have hn' := Rat.natCast_pos.mpr hn
  have hκ : (nu/(T:Rat))/2<κ := by
    have hs : halfMass T=(nu/(T:Rat))/2 := by unfold halfMass; grind
    rw [←hs]; exact hk
  have hmass : 0<nu/(T:Rat) := by rw [Rat.div_def]; exact Rat.mul_pos nu_positive (Rat.inv_pos.mpr ht')
  have hy := Place.sourceY_gt N T L (i+1) hn ht (by omega)
  have hz := Place.spacing_gt N T L i hn ht
  rw [←Loads.delta_eq] at hy hz
  have hb := Scores.lemma48 (nu/(T:Rat)) (Place.zOf N T L) κ _ _ hmass (Place.zOf_pos N T L hn ht) hκ hy hz
  have lim : FwdN.muStar J L N T≤1/(power (863+L)*((N:Rat)*((T:Rat)*(T:Rat)))) :=
    Rat.le_trans (show FwdN.muStar J L N T≤_ from Std.min_le_right) Std.min_le_left
  apply Rat.le_trans lim
  apply Rat.le_trans _ (Rat.le_of_lt hb)
  have hnueq : Scores.nu=nu := rfl
  have hcancel := Rat.mul_inv_cancel nu (Rat.ne_of_gt nu_positive)
  have lc (a b c : Rat) : a*(b*c)=b*(a*c) := by rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]
  have coeff : nu/(T:Rat)/nu=1/(T:Rat) := by
    simp only [Rat.div_def,Rat.one_mul]
    calc
      nu*(T:Rat)⁻¹*nu⁻¹=(nu*nu⁻¹)*(T:Rat)⁻¹ := by simp only [Rat.mul_assoc,lc,Rat.mul_comm]
      _=(T:Rat)⁻¹ := by rw [hcancel,Rat.one_mul]
  rw [hnueq,coeff,power_add 863 L]
  simp only [Place.zOf,power,Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
  apply le_of_eq_of_le ?_ Rat.le_refl
  simp only [Rat.mul_assoc,lc,Rat.mul_comm]

#print axioms quarter_mass_paid
#print axioms doublet_paid
end ConvexUnfolding.SectionK.SourceSpokes
