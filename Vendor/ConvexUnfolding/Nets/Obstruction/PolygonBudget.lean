module

public import ConvexUnfolding.Nets.Obstruction.PolygonAngles

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict angle defect from a convex polygonal vertex section

A cyclic sequence of developed face triangles has one half turn per triangle.
At each section vertex the two developed base angles strictly exceed the
section polygon angle. Cancelling the polygon angle sum bounds the apex sum.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.PolygonBudget

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Strong.FanOrder (cr)
open AngleAddition (Angle add Before before_add before_trans)
open AngleComparison (Same halves same_refl same_symm same_trans same_add before_add_iff)
open PolygonAngles (angle middle polygon add_respects add_halves)

local instance : Std.Associative add := ⟨AngleAddition.add_assoc⟩
local instance : Std.Commutative add := ⟨AngleAddition.add_comm⟩

private theorem zero_add (a : Angle) : add (halves 0) a = a := by
  rw [AngleAddition.add_comm]
  exact PolygonAngles.add_zero a

theorem transport (a b x y : Angle) (h : Before a b) (ha : Same a x) (hb : Same b y) : Before x y := by
  obtain ⟨ea,s,hs,ex⟩ := ha
  obtain ⟨eb,t,ht,ey⟩ := hb
  rcases h with h|⟨e,h⟩
  · exact Or.inl (by omega)
  · refine Or.inr ⟨by omega,?_⟩
    rw [ex,ey]
    have eq : cr (AngleComparison.scale s a.ray) (AngleComparison.scale t b.ray)=s*t*cr a.ray b.ray := by
      unfold cr AngleComparison.scale; grind
    rw [eq]; exact Rat.mul_pos (Rat.mul_pos hs ht) h

private theorem both_before (a b x y : Angle) (h : Before a b) (k : Before x y) : Before (add a x) (add b y) := by
  apply before_trans _ (add b x) _ (before_add _ _ _ h)
  rw [AngleAddition.add_comm b x,AngleAddition.add_comm b y]
  exact before_add _ _ _ k

noncomputable def total (f : Nat → Angle) : Nat → Angle
  | 0 => halves 0
  | n+1 => add (total f n) (f n)

theorem total_shift (f : Nat → Angle) (n : Nat) : total f (n+1)=add (f 0) (total (fun i => f (i+1)) n) := by
  induction n with
  | zero => simp only [total,zero_add,PolygonAngles.add_zero]
  | succ n ih => rw [total,ih,total,AngleAddition.add_assoc]

private theorem triangles (X L R : Nat → Angle) (n : Nat)
    (h : ∀i, i<n → Same (add (X i) (add (L i) (R i))) (halves 1)) :
    Same (add (total X n) (add (total L n) (total R n))) (halves n) := by
  induction n with
  | zero => simp only [total,zero_add]; exact same_refl _
  | succ n ih =>
    have old := ih (fun i hi => h i (by omega))
    have new := add_respects old (h n (by omega))
    rw [add_halves] at new
    have e : add (total X (n+1)) (add (total L (n+1)) (total R (n+1))) =
        add (add (total X n) (add (total L n) (total R n))) (add (X n) (add (L n) (R n))) := by
      simp only [total]; ac_rfl
    rw [e]; exact new

private theorem middle_grow (P : Nat → Point Rat) (L R : Nat → Angle) (k : Nat)
    (h : ∀i, i<k+1 → Before (angle (P (i+1)) (P (i+2)) (P i)) (add (L (i+1)) (R i))) :
    Before (middle P (k+1)) (add (total (fun j => L (j+1)) (k+1)) (total R (k+1))) := by
  induction k with
  | zero => simpa only [middle,total,zero_add] using h 0 (by decide)
  | succ k ih =>
    have old := ih (fun i hi => h i (by omega))
    have last := both_before _ _ _ _ old (h (k+1) (by omega))
    change Before _ (add (add (total (fun j => L (j+1)) (k+1)) (L (k+2))) (add (total R (k+1)) (R (k+1))))
    have e : add (add (total (fun j => L (j+1)) (k+1)) (L (k+2))) (add (total R (k+1)) (R (k+1))) =
        add (add (total (fun j => L (j+1)) (k+1)) (total R (k+1))) (add (L (k+2)) (R (k+1))) := by ac_rfl
    rw [e]; exact last

/-- The complete ring of intrinsic apex angles is strictly below two half
turns. Face β and γ are its base angles at the outgoing and incoming edge
respectively. Both wraparound endpoints of the ring are checked. -/
theorem strict_defect (P : Nat → Point Rat) (X L R : Nat → Angle) (k : Nat)
    (hp : ∀i j t, i<j → j<t → t<k+3 → 0<orient (P i) (P j) (P t))
    (htri : ∀i, i<k+3 → Same (add (X i) (add (L i) (R i))) (halves 1))
    (h0 : Before (angle (P 0) (P 1) (P (k+2))) (add (L 0) (R (k+2))))
    (hm : ∀i, i<k+1 → Before (angle (P (i+1)) (P (i+2)) (P i)) (add (L (i+1)) (R i)))
    (he : Before (angle (P (k+2)) (P 0) (P (k+1))) (add (L (k+2)) (R (k+1)))) :
    Before (total X (k+3)) (halves 2) := by
  have base := both_before _ _ _ _ (both_before _ _ _ _ h0 (middle_grow _ _ _ _ hm)) he
  have e : add (add (add (L 0) (R (k+2))) (add (total (fun j => L (j+1)) (k+1)) (total R (k+1))))
      (add (L (k+2)) (R (k+1))) = add (total L (k+3)) (total R (k+3)) := by
    change _=add (add (total L (k+2)) (L (k+2))) (add (add (total R (k+1)) (R (k+1))) (R (k+2)))
    rw [total_shift L (k+1)]
    ac_rfl
  rw [e] at base
  have bound := before_add (polygon P k) _ (total X (k+3)) base
  rw [AngleAddition.add_comm (polygon P k),AngleAddition.add_comm (add (total L (k+3)) (total R (k+3)))] at bound
  have p := PolygonAngles.polygon_half_turns P k hp
  have hr := triangles X L R (k+3) htri
  have s := transport _ _ _ _ bound (add_respects (same_refl _) p) hr
  apply (before_add_iff _ _ (halves (k+1))).mp
  rw [add_halves,show 2+(k+1)=k+3 by omega]
  exact s

end ConvexUnfolding.SectionJ.PolygonBudget

#print axioms ConvexUnfolding.SectionJ.PolygonBudget.strict_defect
