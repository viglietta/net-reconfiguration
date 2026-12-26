module

public import ConvexUnfolding.Nets.Obstruction.AngleComparison
public import ConvexUnfolding.Nets.Obstruction.TriangleAngles

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The angle sum of a strictly convex rational section polygon

Adding a last vertex splits the two previous terminal angles. The three
new pieces form one triangle in the section, so their sum is exactly one
half turn.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.PolygonAngles

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Strong.FanOrder (up rot cr vsub)
open AngleAddition (Angle add)
open AngleComparison (Same same_refl same_symm same_trans same_add scale halves same_halves)
open TriangleAngles (radial interiorAngle norm)

local instance : Std.Associative add := ⟨AngleAddition.add_assoc⟩
local instance : Std.Commutative add := ⟨AngleAddition.add_comm⟩

noncomputable def angle (o a b : Point Rat) : Angle :=
  if h : 0<orient o a b then interiorAngle o a b h else halves 0

theorem angle_eq (o a b : Point Rat) (h : 0<orient o a b) : angle o a b=interiorAngle o a b h :=
  dite_eq_left h

theorem add_respects {a b c d : Angle} (ha : Same a b) (hc : Same c d) : Same (add a c) (add b d) := by
  apply same_trans _ (add b c) _ (same_add a b c ha)
  rw [AngleAddition.add_comm b c,AngleAddition.add_comm b d]
  exact same_add c d b hc

theorem add_halves (n m : Nat) : add (halves n) (halves m)=halves (n+m) := by
  have he : AngleAddition.prod (halves n).ray (halves m).ray=(1,0) := by
    change AngleAddition.prod (1,0) (1,0)=(1,0)
    apply Prod.ext <;> unfold AngleAddition.prod <;> dsimp only <;> grind
  have hu : up (AngleAddition.prod (halves n).ray (halves m).ray) := by
    rw [he]; exact Or.inr ⟨rfl,by decide⟩
  rw [AngleAddition.add_of_up _ _ hu]
  congr 1

theorem add_zero (a : Angle) : add a (halves 0)=a := by
  have he : AngleAddition.prod a.ray (halves 0).ray=a.ray := by
    unfold halves AngleAddition.prod
    apply Prod.ext <;> dsimp only <;> grind
  have hup : up (AngleAddition.prod a.ray (halves 0).ray) := by rw [he]; exact a.upper
  rw [AngleAddition.add_of_up _ _ hup]
  cases a; simp_all [halves]

private theorem cyc (a b c : Point Rat) : orient a b c=orient b c a := by unfold orient; grind

theorem triple_half (a b c : Point Rat) (h : 0<orient a b c) :
    Same (add (add (angle a b c) (angle b c a)) (angle c a b)) (halves 1) := by
  have hb : 0<orient b c a := (cyc a b c) ▸ h
  have hc : 0<orient c a b := (cyc b c a) ▸ hb
  rw [angle_eq _ _ _ h,angle_eq _ _ _ hb,angle_eq _ _ _ hc]
  have sum := TriangleAngles.triangle_sum a b c h
  exact same_symm _ _ (same_halves _ sum.1 sum.2)

theorem split_angle (o a m b : Point Rat)
    (ham : 0<orient o a m) (hmb : 0<orient o m b) (hab : 0<orient o a b) :
    Same (angle o a b) (add (angle o a m) (angle o m b)) := by
  have hn : 0<norm (vsub m o) := by
    apply ConvexUnfolding.SectionI.Strong.FanOrder.norm_pos
    apply Classical.byContradiction
    intro h
    unfold ConvexUnfolding.SectionI.Strong.FanOrder.NZ vsub at h
    have hx : m.1-o.1=0 := by grind
    have hy : m.2-o.2=0 := by grind
    unfold orient at ham; rw [hx,hy] at ham; grind
  have e : AngleAddition.prod (radial o a m) (radial o m b)=scale (norm (vsub m o)) (radial o a b) := by
    unfold AngleAddition.prod scale norm radial rot cr vsub
    apply Prod.ext <;> dsimp only <;> grind
  have hp : up (AngleAddition.prod (radial o a m) (radial o m b)) := by
    rw [e]; exact Or.inl (Rat.mul_pos hn hab)
  rw [angle_eq _ _ _ hab,angle_eq _ _ _ ham,angle_eq _ _ _ hmb,
    AngleAddition.add_of_up (interiorAngle _ _ _ ham) (interiorAngle _ _ _ hmb) hp]
  exact ⟨rfl,norm (vsub m o),hn,e⟩

noncomputable def middle (P : Nat → Point Rat) : Nat → Angle
  | 0 => halves 0
  | k+1 => add (middle P k) (angle (P (k+1)) (P (k+2)) (P k))

noncomputable def polygon (P : Nat → Point Rat) (k : Nat) : Angle :=
  add (add (angle (P 0) (P 1) (P (k+2))) (middle P (k+1)))
    (angle (P (k+2)) (P 0) (P (k+1)))

/-- For a polygon with `k+3` vertices in strict cyclic order, the angle
sum is exactly `k+1` half turns. -/
theorem polygon_half_turns (P : Nat → Point Rat) (k : Nat)
    (h : ∀i j t, i<j → j<t → t<k+3 → 0<orient (P i) (P j) (P t)) :
    Same (polygon P k) (halves (k+1)) := by
  induction k with
  | zero =>
    have base := triple_half (P 0) (P 1) (P 2) (h 0 1 2 (by decide) (by decide) (by decide))
    simpa only [polygon,middle,AngleAddition.add_comm (halves 0),add_zero] using base
  | succ k ih =>
    let A := angle (P 0) (P 1) (P (k+2))
    let M := middle P (k+1)
    let L := angle (P (k+2)) (P 0) (P (k+1))
    let X := angle (P 0) (P (k+2)) (P (k+3))
    let Y := angle (P (k+2)) (P (k+3)) (P 0)
    let Z := angle (P (k+3)) (P 0) (P (k+2))
    have hprior := ih (fun i j t hij hjt ht => h i j t hij hjt (by omega))
    have eA : Same (angle (P 0) (P 1) (P (k+3))) (add A X) :=
      split_angle _ _ _ _ (h 0 1 (k+2) (by omega) (by omega) (by omega))
        (h 0 (k+2) (k+3) (by omega) (by omega) (by omega)) (h 0 1 (k+3) (by omega) (by omega) (by omega))
    have ht (i j t : Nat) (hij : i<j) (hjt : j<t) (ht : t<k+4) :
        0<orient (P j) (P t) (P i) ∧ 0<orient (P t) (P i) (P j) := by
      have h1 := h i j t hij hjt ht
      rw [cyc] at h1
      exact ⟨h1,(cyc _ _ _) ▸ h1⟩
    have eL : Same (angle (P (k+2)) (P (k+3)) (P (k+1))) (add Y L) :=
      split_angle _ _ _ _ (ht 0 (k+2) (k+3) (by omega) (by omega) (by omega)).1
        (ht 0 (k+1) (k+2) (by omega) (by omega) (by omega)).2
        (ht (k+1) (k+2) (k+3) (by omega) (by omega) (by omega)).1
    have tri : Same (add (add X Y) Z) (halves 1) :=
      triple_half (P 0) (P (k+2)) (P (k+3)) (h _ _ _ (by omega) (by omega) (by omega))
    have e : Same (polygon P (k+1)) (add (add (add A X) (add M (add Y L))) Z) :=
      add_respects (add_respects eA (add_respects (same_refl M) eL)) (same_refl Z)
    have reorder : add (add (add A X) (add M (add Y L))) Z = add (polygon P k) (add (add X Y) Z) := by
      change _=add (add (add A M) L) _
      ac_rfl
    rw [reorder] at e
    have last := same_trans _ _ _ e (add_respects hprior tri)
    rw [add_halves] at last
    exact last

end ConvexUnfolding.SectionJ.PolygonAngles

#print axioms ConvexUnfolding.SectionJ.PolygonAngles.polygon_half_turns
