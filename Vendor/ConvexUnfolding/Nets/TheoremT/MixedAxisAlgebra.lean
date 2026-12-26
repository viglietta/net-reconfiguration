module
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
public import ConvexUnfolding.Nets.TheoremT.SourceComparisonGrid
public import ConvexUnfolding.Nets.Fibers.SourcePlacementFacts

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Interpreting a separating axis on continuously varying source ordinates

Both source parameters range from zero to one. The signed determinant
is affine in the two parameters because every corner has fixed abscissa.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC.SourcePlacement ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.Fib.Place
open ConvexUnfolding.SectionK.ExteriorGrid

def valY (s : LinearY) (u v : Rat) : Rat := (s.c : Rat)+(s.u : Rat)*u+(s.v : Rat)*v

def point (s : Column) (u v : Rat) : Rat × Rat :=
  ((s.x : Rat)/baseDen,valY s.y u v/baseDen)

def compare (a b c p : Rat × Rat) : Rat :=
  (b.1-a.1)*(p.2-c.2)-(b.2-a.2)*(p.1-c.1)

theorem exact_line (a b c p : Column) (u v : Rat) :
    compare (point a u v) (point b u v) (point c u v) (point p u v)=
      valY (testLine a b c p) u v/(baseDen*baseDen) := by
  simp only [compare,point,valY,testLine,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,
    Rat.div_def,Rat.inv_mul_rev]
  grind

theorem coefficient_lower (a : Int) (u : Rat) (h0 : 0≤u) (h1 : u≤1) :
    ((min 0 a : Int) : Rat)≤(a:Rat)*u := by
  by_cases ha : 0≤a
  · rw [Int.min_eq_left ha,Rat.intCast_zero]
    exact Rat.mul_nonneg (show (0:Rat)≤(a:Rat) by exact_mod_cast ha) h0
  · rw [Int.min_eq_right (show a≤0 by omega)]
    have haq : (a:Rat)≤0 := by exact_mod_cast (show a≤0 by omega)
    have h := Rat.mul_le_mul_of_nonneg_left h1 (show 0≤ -(a:Rat) by grind)
    grind

theorem positive_line (s : LinearY) (h : positive s=true) (u v : Rat)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) : 0<valY s u v := by
  have hi : 0<s.c+min 0 s.u+min 0 s.v := of_decide_eq_true h
  have hh : (0:Rat)< (s.c:Rat)+((min 0 s.u : Int):Rat)+((min 0 s.v : Int):Rat) := by exact_mod_cast hi
  have h1 := coefficient_lower s.u u hu.1 hu.2
  have h2 := coefficient_lower s.v v hv.1 hv.2
  unfold valY
  grind

theorem signLine_value (q : Bool) (s : LinearY) (u v : Rat) :
    valY (signLine q s) u v=(if q then (1:Rat) else -1)*valY s u v := by
  cases q <;> simp only [signLine,valY,Rat.intCast_neg,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem comparison_positive (q : Bool) (a b c p : Column)
    (h : positive (signLine q (testLine a b c p))=true)
    (u v : Rat) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) :
    0<(if q then (1:Rat) else -1)*compare (point a u v) (point b u v) (point c u v) (point p u v) := by
  have hp := positive_line _ h u v hu hv
  rw [signLine_value] at hp
  have hd := Rat.inv_pos.mpr (Rat.mul_pos base_pos base_pos)
  rw [exact_line,Rat.div_def,←Rat.mul_assoc]
  exact Rat.mul_pos hp hd

theorem coordinate_constants :
    (integerDen : Rat)=baseDen ∧ ((integerDen/2 : Int):Rat)=baseDen/2 ∧
    (centerInt : Rat)=baseDen*centerY ∧ (lowerInt : Rat)=baseDen*(centerY-centerY/1000000) ∧
    (topInt : Rat)=baseDen*rootY := by decide +kernel

def parameter (N T L i : Nat) : Rat := 1-1000000*(epsilon T L*((i:Rat)/(N:Rat)))

theorem parameter_bounds (N T L i : Nat) (hT : 0<T) (hi : i≤N) (hn : 0<N) :
    0≤parameter N T L i ∧ parameter N T L i≤1 := by
  have hdiv0 := ratio_nonneg i N hn
  have hdiv := ratio_le_one i N hn hi
  have ha := Rat.mul_nonneg (epsilon_nonneg T L hT) hdiv0
  have hb := Rat.mul_le_mul_of_nonneg_left hdiv (epsilon_nonneg T L hT)
  have he := epsilon_le T L hT
  unfold parameter
  grind

theorem site_points (u v : Rat) :
    point (site 0) u v=(0,0) ∧ point (site 1) u v=(1,0) ∧
    point (site 2) u v=(1/2,rootY) ∧ point (site 3) u v=(1/2,centerY) ∧
    point (site 4) u v=(1/2,centerY-centerY/1000000+(centerY/1000000)*u) ∧
    point (site 5) u v=(1/2,centerY-centerY/1000000+(centerY/1000000)*v) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := coordinate_constants
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_gt base_pos)
  simp only [point,site,constantPt,valY,Rat.intCast_sub,Rat.intCast_zero,h1,h2,h3,h4,h5,
    Rat.div_def,Prod.mk.injEq,Rat.zero_mul,Rat.zero_add,Rat.add_zero]
  grind

theorem parameter_ordinate (N T L i : Nat) :
    centerY-centerY/1000000+centerY/1000000*parameter N T L i=literalSourceY N T L i := by
  rw [literalSourceY_eq]
  simp only [sourceY,parameter]
  grind

theorem exterior_points (j w : Nat) (u v : Rat) :
    point (extPt j w) u v=ExteriorAtlas.scaledPoint latticeDen (ExteriorAtlas.footprintI j w) := by
  simp only [point,extPt,constantPt,valY,ExteriorAtlas.scaledPoint,Rat.intCast_mul,Rat.intCast_ofNat,
    Rat.intCast_zero,Rat.zero_mul,Rat.add_zero,Rat.div_def,baseDen,Rat.inv_mul_rev,Prod.mk.injEq]
  constructor <;> grind

#print axioms comparison_positive
#print axioms site_points
end ConvexUnfolding.SectionK.MixedFaces
