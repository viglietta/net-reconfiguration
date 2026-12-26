import Bridge.JointScale
import Bridge.FixedTail

namespace Bridge.Correct
open SingleCut Padded ConvexUnfolding SectionC
open SourceReferenceGradients SourceSlopeOrder SourceReferenceCurvature
open SourcePlacement SourceCurvatureCycle DyadicBounds
open Chain Chain.Patch Lean.Grind
set_option maxHeartbeats 500000
open SectionI SectionI.Val RationalArea SectionC.CircuitBounds GuardErrors
noncomputable section
variable {N A k : Nat} {g h : Line} {x : Sample}
open BinaryTarget

theorem Joint.increases (j : Joint N g h x) : g.m < h.m := by
  have := radius_pos (2*N+603)
  have := j.gap
  grind only

theorem Joint.meets (j : Joint N g h x) (fine : 2*N+605 ≤ 2*k) :
    g.atY (Con.squeezeOf k) (joint (Con.squeezeOf k) g h) =
      h.atY (Con.squeezeOf k) (joint (Con.squeezeOf k) g h) :=
  (LineCorrection.stable (Con.squeezeOf k) g.m g.c h.m h.c x.1 x.2 1
    j.first j.second (Rat.le_of_lt j.box.2.2.1) j.increases j.left.slope j.right.slope
    (j.left.ready k) (j.right.ready k) (j.stable_gap fine)).2.1

private theorem remove_factor {r b E v : Rat} (pos : 0 < r) (lim : E ≤ r*b)
    (e : -E ≤ r*v ∧ r*v ≤ E) : Bounded v b := by
  exact ⟨Rat.le_of_mul_le_mul_right (by grind only) pos,
    Rat.le_of_mul_le_mul_right (by grind only) pos⟩

private theorem estimate (j : Joint N g h x) (a : 2*N+606 ≤ A) (k : Nat) {r : Rat}
    (r0 : 0 ≤ r) (r4 : r ≤ 4) :
    r * budget g h k * x.2 ≤ (h.m-g.m) * deviation A k := by
  have ⟨lo,hi⟩ := budget_bound j.left j.right k
  have e := Rat.mul_le_mul_of_nonneg_right r4 lo
  have z : x.2 ≤ 1 := Rat.le_trans j.box.2.2.2 (radius_le_one _)
  have l := Rat.mul_le_mul_of_nonneg_left z (Rat.mul_nonneg r0 lo)
  have f := j.reserve a k
  grind only

theorem Joint.close (j : Joint N g h x) (a : 2*N+606 ≤ A) (fine : 2*N+605 ≤ 2*k) :
    VBounded (sub3 (Concrete.unscale k (g.atY (Con.squeezeOf k)
      (joint (Con.squeezeOf k) g h))) (samplePoint x)) (deviation A k) := by
  have ⟨_,_,y,z⟩ := LineCorrection.stable (Con.squeezeOf k) g.m g.c h.m h.c x.1 x.2 1
    j.first j.second (Rat.le_of_lt j.box.2.2.1) j.increases j.left.slope j.right.slope
    (j.left.ready k) (j.right.ready k) (j.stable_gap fine)
  have p := j.increases
  have pos : 0 < h.m-g.m := by grind only
  have lo := j.left.slope.1
  have hi := j.right.slope.2
  refine ⟨?_,remove_factor pos (estimate j a k (r:=2) (by decide) (by decide)) y,?_⟩
  · change Bounded (1/2-1/2) (deviation A k)
    have nn : 0 ≤ deviation A k := Rat.mul_nonneg (power_nonneg A) (Rat.le_of_lt (fourth_pos k))
    unfold Bounded
    grind only
  · simp only [sub3,Concrete.unscale,Line.atY,LineCorrection.pt,LineCorrection.height,samplePoint]
    rw [Rat.mul_assoc,Rat.mul_comm (Con.squeezeOf k), Rat.mul_div_cancel
      (Rat.ne_of_gt (squeezeOf_pos k))]
    exact remove_factor pos (estimate j a k (r:=h.m-g.m+2*1) (by grind only) (by grind only)) z

theorem spine_bound {ι : Type} (d : Problem ι) {p q L : Nat} (fine : Precision d p q L)
    (a : 2*count d+606 ≤ A) (u : 2*count d+605 ≤ 2*k) {v : Point d} (mem : v ∈ column d) :
    VBounded (sub3 (Concrete.unscale k (spine d p q (Con.squeezeOf k) v))
      (samplePoint (source d p q v))) (deviation A k) := by
  obtain ⟨s,x,cs,e,_⟩ := read d fine v mem
  rw [spine,source,e]
  exact (joint_bound d fine mem e).close a u

end
end Bridge.Correct
