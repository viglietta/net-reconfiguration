module

public import ConvexUnfolding.Nets.Obstruction.AngleAddition

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Angle sums and strict chord comparison in rational coordinates
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TriangleAngles

open ConvexUnfolding.SectionI.Strong.FanOrder (up cr rot vsub)
open ConvexUnfolding.TriangleSemantics
open AngleAddition (Angle Vec Before prod add)

def radial (o a b : Point Rat) : Vec := rot (vsub a o) (vsub b o)

private theorem radial_y (o a b : Point Rat) : (radial o a b).2=orient o a b := rfl

def interiorAngle (o a b : Point Rat) (h : 0<orient o a b) : Angle :=
  ⟨0,radial o a b,Or.inl h⟩

def norm (p : Vec) := p.1*p.1+p.2*p.2

private theorem strict_norm (o a b : Point Rat) (h : orient o a b≠0) : 0<norm (vsub b a) := by
  apply ConvexUnfolding.SectionI.Strong.FanOrder.norm_pos
  apply Classical.byContradiction
  intro hn
  unfold ConvexUnfolding.SectionI.Strong.FanOrder.NZ vsub at hn
  unfold orient at h
  grind

/-- Positions of the three positive angles of a triangle add to
one half turn, even though the residual ray retains a positive scale. -/
theorem triangle_sum (o a b : Point Rat) (h : 0<orient o a b) :
    let p := interiorAngle o a b h
    let q := interiorAngle a b o (by unfold orient at *; grind)
    let r := interiorAngle b o a (by unfold orient at *; grind)
    (add (add p q) r).halves=1 ∧ (add (add p q) r).ray.2=0 := by
  classical
  have n1 := strict_norm o a b (by grind)
  have n2 := strict_norm a b o (by unfold orient at *; grind)
  have n3 := strict_norm b o a (by unfold orient at *; grind)
  have ey : (prod (radial o a b) (radial a b o)).2=orient o a b*norm (vsub a o) := by
    unfold prod radial rot cr vsub norm orient
    grind
  have hup : up (prod (radial o a b) (radial a b o)) := Or.inl (by rw [ey]; exact Rat.mul_pos h n3)
  have chain : prod (prod (radial o a b) (radial a b o)) (radial b o a) =
      (-(norm (vsub a o)*norm (vsub b a)*norm (vsub o b)),0) := by
    unfold prod radial rot cr vsub norm
    apply Prod.ext <;> dsimp only <;> grind
  have hpos := Rat.mul_pos (Rat.mul_pos n3 n1) n2
  have hdown : ¬up (prod (prod (radial o a b) (radial a b o)) (radial b o a)) := by
    rw [chain]
    unfold up
    grind
  dsimp only
  rw [AngleAddition.add_of_up (interiorAngle o a b h) (interiorAngle a b o (by unfold orient at *; grind)) hup,
    AngleAddition.add_of_down _ _ hdown]
  refine ⟨rfl,?_⟩
  change -(prod (prod (radial o a b) (radial a b o)) (radial b o a)).2=0
  rw [chain]
  change -(0 : Rat)=0
  decide

/-- In the upper half plane, a smaller horizontal coordinate at fixed
radius means a strictly larger angle. -/
theorem angle_of_horizontal (p q : Vec) (hp : 0<p.2) (hq : 0<q.2)
    (he : p.1*p.1+p.2*p.2=q.1*q.1+q.2*q.2) (hx : q.1<p.1) : 0<cr p q := by
  let step := p.1*p.1+p.2*p.2+p.1*q.1+p.2*q.2
  have hs : 0<step := by
    have h1 := RationalArea.rational_square_nonneg (p.1+q.1)
    have h2 := Rat.mul_pos (show 0<p.2+q.2 by grind) (show 0<p.2+q.2 by grind)
    unfold step
    grind
  have e : cr p q*(p.2+q.2)=(p.1-q.1)*step := by
    unfold cr step
    grind
  have hh := Rat.mul_pos (show 0<p.1-q.1 by grind) hs
  apply Classical.byContradiction
  intro hn
  have h0 := Rat.mul_nonneg (show 0≤ -cr p q by grind) (show 0≤p.2+q.2 by grind)
  grind


private theorem norm_radial (o a b : Point Rat) :
    norm (radial o a b)=norm (vsub a o)*norm (vsub b o) := by
  unfold norm radial rot cr vsub
  grind

private theorem chord (o a b : Point Rat) :
    norm (vsub a b)=norm (vsub a o)+norm (vsub b o)-2*(radial o a b).1 := by
  unfold norm radial rot vsub
  grind

/-- The strict opening of a chord forces the sum of the two developed
base angles to exceed the interior angle of the planar section. This
also handles a reflex developed angle. -/
theorem base_angles_grow (o a b c A B C : Point Rat)
    (h0 : 0<orient B C A) (h1 : 0<orient b c o) (h2 : 0<orient b o a)
    (hBA : norm (vsub a b)=norm (vsub A B)) (hBC : norm (vsub c b)=norm (vsub C B))
    (hgap : norm (vsub A C)<norm (vsub a c)) :
    Before (interiorAngle B C A h0) (add (interiorAngle b c o h1) (interiorAngle b o a h2)) := by
  let p := radial b c o
  let q := radial b o a
  let old := radial B C A
  let new := radial b c a
  have scale : prod p q=(norm (vsub o b)*new.1,norm (vsub o b)*new.2) := by
    unfold p q new prod radial rot cr norm vsub
    apply Prod.ext <;> dsimp only <;> grind
  have hk := strict_norm c b o (by unfold orient at h1 ⊢; grind)
  by_cases h : up (prod p q)
  · have hy := AngleAddition.product_positive_y p q (Or.inl h1) h2 h
    have hn : 0<new.2 := by
      rw [scale] at hy
      exact (Rat.mul_pos_iff_of_pos_left hk).mp hy
    have hnorm : norm old=norm new := by
      unfold old new
      rw [norm_radial,norm_radial,hBA,hBC]
    have dot_comm (x y z : Point Rat) : (radial x y z).1=(radial x z y).1 := by unfold radial rot; grind
    have oldC := chord B A C
    have newC := chord b a c
    rw [dot_comm B A C] at oldC
    rw [dot_comm b a c,hBA,hBC] at newC
    have hx : new.1<old.1 := by unfold old new; grind
    have crpos := angle_of_horizontal old new h0 hn hnorm hx
    rw [AngleAddition.add_of_up (interiorAngle b c o h1) (interiorAngle b o a h2) h]
    apply Or.inr
    refine ⟨rfl,?_⟩
    change 0<cr old (prod p q)
    rw [scale]
    have he : cr old (norm (vsub o b)*new.1,norm (vsub o b)*new.2)=norm (vsub o b)*cr old new := by
      unfold cr; grind
    rw [he]
    exact Rat.mul_pos hk crpos
  · rw [AngleAddition.add_of_down (interiorAngle b c o h1) (interiorAngle b o a h2) h]
    exact Or.inl (show (0 : Nat)<1 by decide)

end ConvexUnfolding.SectionJ.TriangleAngles

#print axioms ConvexUnfolding.SectionJ.TriangleAngles.triangle_sum
#print axioms ConvexUnfolding.SectionJ.TriangleAngles.angle_of_horizontal

#print axioms ConvexUnfolding.SectionJ.TriangleAngles.base_angles_grow
