import Bridge.PatchGeometry

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open SectionC.DyadicBounds SingleCut Chain Chain.Cuts GuardErrors
open Bridge.ExtraAngle (dir)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 500000

theorem rotate (up : Bool) (E : Point Rat) (P : Nat → Point Rat) (a v : Nat) :
    det (dir up E) (sub (P v) (P a)) = ExtraAngle.det E (rel P up a v) := by
  cases up <;> simp [dir,det,sub,rel,ExtraAngle.flip,ExtraAngle.det] <;> grind only

private theorem inward (up : Bool) (E : Point Rat) (P : Nat → Point Rat) (a t : Nat) :
    signed up (dot (dir up E) (sub (P a) (P t))) = - ExtraAngle.dot E (rel P up a t) := by
  cases up <;> simp [signed,dir,dot,sub,rel,ExtraAngle.flip,ExtraAngle.dot] <;> grind only

private theorem to_root (up : Bool) (E : Point Rat) (P : Nat → Point Rat) (a t : Nat) :
    signed up (dot (dir up E) (sub (P 1) (P t))) =
      ExtraAngle.dot E (rel P up a 1) - ExtraAngle.dot E (rel P up a t) := by
  cases up <;> simp [signed,dir,dot,sub,rel,ExtraAngle.flip,ExtraAngle.dot] <;> grind only

variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
  {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
  {p q L H C A k f : Nat} {mask : List Bool}
  (s : Scene I reg p q H C A k f mask)
  {a b c u : Nat} {up : Bool} {l : Sum (Fin n) Bool × Bool}
  (pr : p ≤ f) (fine : Precision I.problem p q L)

abbrev err := CornerBounds.loss (t k) s.B

include pr fine in
theorem budget : err s < unit I.problem*radius p/256 := by
  have pos := unit_lower fine.two
  have r := s.reserve (2*Padded.count I.problem+600+p+8) (by unfold fractionBits; omega)
  rw [radius_plus,radius_plus,show radius 8 = 1/256 by decide +kernel] at r
  have := Rat.mul_le_mul_of_nonneg_right pos (radius_nonneg p)
  unfold err
  grind

include pr fine in
theorem spacing : err s < radius p/64 := by
  have := budget s pr fine
  have := Rat.mul_le_mul_of_nonneg_right (unit_le I.problem) (radius_nonneg p)
  have := radius_pos p
  grind

include pr fine in
theorem speed_gap (h : Here I.problem u) {z : Rat} (high : radius p/64 < z) :
    err s < charge I.problem p q u * z := by
  have := budget s pr fine
  have lo := charge_min fine h
  have pos := unit_pos I.problem
  have := Rat.mul_le_mul_of_nonneg_right lo (radius_nonneg p)
  have := Rat.mul_lt_mul_of_pos_left high (by grind : 0 < charge I.problem p q u)
  grind

variable (m : Mark I.problem l up a b c u)
    (o : Opening (reg.full.kept mask) (Sequence.flags I.problem) up a b c u)
include fine m o

theorem shift (E : Point Rat) :
    let P := position I.problem p q
    det (dir up E) (sub (velocity s (t3 up a u) a) (velocity s (s1 up a b u) a)) =
      charge I.problem p q u * (-ExtraAngle.dot E (rel P up a u)) := by
  intro P
  have h := leaf_shift s fine m o (dir up E)
  rw [← inward]
  cases up <;> simp only [signed,↓reduceIte,Bool.false_eq_true] at h ⊢ <;> grind only

include pr in
theorem root_speed {r : Rat} (y : Rays (position I.problem p q) up a b c u (radius p) r) :
    err s < det (dir up (ExtraAngle.right r))
      (sub (velocity s (t1 up a c) 1) (velocity s (s2 up a b) 1)) := by
  let P := position I.problem p q
  let E := ExtraAngle.right r
  have h := outer_shift s fine m o (dir up E)
  have neg : ExtraAngle.dot E (rel P up a u) < -radius p/64 := y.angle.s2t1.1
  have gt : 0 ≤ ExtraAngle.dot E (rel P up a 1) := by
    change 0 ≤ ExtraAngle.dot E (rel (position I.problem p q) up a 1)
    rw [y.right]
    have rr : 0 ≤ r*r := by
      rcases (Rat.le_total : 0 ≤ r ∨ r ≤ 0) with a | a
      · exact Rat.mul_nonneg a a
      · have b : 0 ≤ -r := by grind only
        have := Rat.mul_nonneg b b
        grind only
    simp only [E,ExtraAngle.dot,ExtraAngle.right]
    grind
  have leaf := speed_gap s pr fine m.live.2
    (z:=signed up (dot (dir up E) (sub (P 1) (P u)))) (by rw [to_root up E P a]; grind)
  have core : 0 ≤ charge I.problem p q a * signed up (dot (dir up E) (sub (P 1) (P a))) := by
    rw [show signed up (dot (dir up E) (sub (P 1) (P a))) = ExtraAngle.dot E (rel P up a 1) from by
      have := inward up E P a 1
      cases up <;> simp only [signed,↓reduceIte,Bool.false_eq_true,dot,sub] at this ⊢ <;> grind only]
    exact Rat.mul_nonneg (by have := charge_min fine m.live.1; have := unit_pos I.problem; grind) gt
  change err s < det (dir up E) _
  cases up <;> simp only [signed,↓reduceIte,Bool.false_eq_true] at h leaf core ⊢ <;> grind only

end
end Bridge.Forward.Fan
