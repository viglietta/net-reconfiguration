module

public import Init

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rational lattice bounds for reflected exterior comparisons

The common lattice gives a signed determinant bound even when the
coordinates in the two edge vectors come from different rim reflections.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorGrid

open Lean.Grind

def Grid (D : Rat) (p : Rat × Rat) : Prop :=
  ∃ a b : Int, D*p.1=(a : Rat) ∧ D*p.2=(b : Rat)

def checkedGrid (D : Rat) (p : Rat × Rat) : Bool :=
  decide (D*p.1=((D*p.1).num : Rat) ∧ D*p.2=((D*p.2).num : Rat))

theorem checked_grid (D : Rat) (p : Rat × Rat) (h : checkedGrid D p=true) : Grid D p :=
  ⟨_,_,of_decide_eq_true h⟩

theorem grid_sub {D : Rat} {p q : Rat × Rat} (hp : Grid D p) (hq : Grid D q) :
    Grid D (p.1-q.1,p.2-q.2) := by
  obtain ⟨px,py,hx,hy⟩ := hp
  obtain ⟨qx,qy,jx,jy⟩ := hq
  exact ⟨px-qx,py-qy,by simp only [Rat.intCast_sub]; grind,
    by simp only [Rat.intCast_sub]; grind⟩

theorem grid_int_affine {D : Rat} {c a b : Rat × Rat} (hc : Grid D c)
    (ha : Grid D a) (hb : Grid D b) (x y : Int) :
    Grid D (c.1+(x : Rat)*a.1+(y : Rat)*b.1,c.2+(x : Rat)*a.2+(y : Rat)*b.2) := by
  obtain ⟨cx,cy,hcx,hcy⟩ := hc
  obtain ⟨ax,ay,hax,hay⟩ := ha
  obtain ⟨bx,bz,hbx,hby⟩ := hb
  exact ⟨cx+x*ax+y*bx,cy+x*ay+y*bz,
    by simp only [Rat.intCast_add,Rat.intCast_mul]; grind,
    by simp only [Rat.intCast_add,Rat.intCast_mul]; grind⟩

/-- A positive two-dimensional determinant on a lattice is at least one unit of area. -/
theorem det_gap {D : Rat} {u v : Rat × Rat} (hD : 0<D) (hu : Grid D u) (hv : Grid D v)
    (hp : 0<u.1*v.2-u.2*v.1) : 1/(D*D)≤u.1*v.2-u.2*v.1 := by
  obtain ⟨a,b,ha,hb⟩ := hu
  obtain ⟨c,d,hc,hd⟩ := hv
  have he : (u.1*v.2-u.2*v.1)*(D*D)=((a*d-b*c : Int) : Rat) := by
    simp only [Rat.intCast_sub,Rat.intCast_mul]
    rw [←ha,←hb,←hc,←hd]
    grind
  have hpos := Rat.mul_pos hp (Rat.mul_pos hD hD)
  rw [he] at hpos
  have hi : (0 : Int)<a*d-b*c := by exact_mod_cast hpos
  have hi1 : (1 : Int)≤a*d-b*c := by omega
  have hr : (1 : Rat)≤((a*d-b*c : Int) : Rat) := by exact_mod_cast hi1
  apply Classical.byContradiction
  intro hneg
  have hh : u.1*v.2-u.2*v.1<1/(D*D) := by grind
  have hh' := (Rat.lt_div_iff (Rat.mul_pos hD hD)).mp hh
  grind

#print axioms det_gap
end ConvexUnfolding.SectionK.ExteriorGrid
