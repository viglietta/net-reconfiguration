module

public import Init

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A finite certificate for proper point-on-edge incidences

A point in the relative interior of a nondegenerate segment occurs strictly
between its endpoint ranks in lexicographic order. A nonzero signed area
modulo a fixed integer then certifies exact noncollinearity.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

open Lean.Grind

def areaI (a b p : Int × Int) : Int :=
  (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)

def residue (m : Int) (p : Int × Int) := (p.1%m,p.2%m)

theorem sub_mod_congr {a b c d n : Int} (h : a%n=b%n) (k : c%n=d%n) :
    (a-c)%n=(b-d)%n := by
  calc
    _=(a%n-c%n)%n := by simp
    _=(b%n-d%n)%n := by rw [h,k]
    _=_ := by simp

theorem mul_mod_congr {a b c d n : Int} (h : a%n=b%n) (k : c%n=d%n) :
    (a*c)%n=(b*d)%n := by
  rw [Int.mul_emod a c,Int.mul_emod b d,h,k]

theorem area_mod (m : Int) (a b p : Int × Int) :
    areaI (residue m a) (residue m b) (residue m p)%m=areaI a b p%m := by
  apply sub_mod_congr <;> apply mul_mod_congr <;> apply sub_mod_congr <;>
    simp only [residue,Int.emod_emod]

def lexPt (a b : Rat × Rat) : Prop := a.1<b.1 ∨ (a.1=b.1 ∧ a.2<b.2)

def betweenPt (a b : Rat × Rat) (t : Rat) := (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2))

theorem interpolation_between (a b : Rat × Rat) (h : lexPt a b) (t : Rat) (ht : 0<t) (ht' : t<1) :
    lexPt a (betweenPt a b t) ∧ lexPt (betweenPt a b t) b := by
  have h1 : 0<1-t := by grind
  have hcoord (x y : Rat) (hxy : x<y) : x<x+t*(y-x) ∧ x+t*(y-x)<y := by
    have hyx : 0<y-x := by grind
    have hp := Rat.mul_pos ht hyx
    have hq := Rat.mul_pos h1 hyx
    grind
  rcases h with hl|⟨hl,hr⟩
  · exact ⟨Or.inl (hcoord _ _ hl).1,Or.inl (hcoord _ _ hl).2⟩
  · have eq : (betweenPt a b t).1=b.1 := by simp only [betweenPt,hl]; grind
    exact ⟨Or.inr ⟨hl.trans eq.symm,(hcoord _ _ hr).1⟩,Or.inr ⟨eq,(hcoord _ _ hr).2⟩⟩

def scaledPoint (D : Rat) (p : Int × Int) : Rat × Rat := ((p.1 : Rat)/D,(p.2 : Rat)/D)

theorem interpolation_area_zero (D : Rat) (hD : D≠0) (a b p : Int × Int) (t : Rat)
    (h : scaledPoint D p=betweenPt (scaledPoint D a) (scaledPoint D b) t) : areaI a b p=0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [scaledPoint,betweenPt] at h1 h2
  have hcoord (z r s : Int) (hh : (z : Rat)/D=(r : Rat)/D+t*((s : Rat)/D-(r : Rat)/D)) :
      (z : Rat)=(r : Rat)+t*((s : Rat)-(r : Rat)) := by
    have rr := Rat.div_mul_cancel (a := (r : Rat)) hD
    have ss := Rat.div_mul_cancel (a := (s : Rat)) hD
    have zz := Rat.div_mul_cancel (a := (z : Rat)) hD
    rw [hh] at zz
    grind
  have hx := hcoord _ _ _ h1
  have hy := hcoord _ _ _ h2
  have hn : ((areaI a b p : Int) : Rat)=0 := by
    simp only [areaI,Rat.intCast_sub,Rat.intCast_mul,hx,hy]
    grind
  exact_mod_cast hn

theorem no_interpolation_of_mod {D : Rat} (hD : D≠0) (m : Int) (a b p : Int × Int)
    (h : areaI (residue m a) (residue m b) (residue m p)%m≠0) (t : Rat) :
    scaledPoint D p≠betweenPt (scaledPoint D a) (scaledPoint D b) t := by
  intro he
  apply h
  rw [area_mod,interpolation_area_zero D hD a b p t he,Int.zero_emod]

#print axioms no_interpolation_of_mod
end ConvexUnfolding.SectionK.ExteriorAtlas
