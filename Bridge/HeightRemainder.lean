import ConvexUnfolding.Nets.Canonical.ReliefScale

namespace Bridge.Forward
open ConvexUnfolding SectionJ.Canonical SectionC.DyadicBounds
set_option maxHeartbeats 600000

theorem height_remainder (N T : Nat) (ht : 1 ≤ T) :
    power 60000 * Perturb.heightError N T ≤ 7*radius 40000 / ((T:Rat)*T) := by
  have h := Rat.mul_le_mul_of_nonneg_left (Perturb.heightError_bounds N T ht).2.2
    (power_nonneg 60000)
  have e : power 60000 * (1/power 100000) = radius 40000 := by
    rw [show 100000 = 60000 + 40000 by rfl, power_add, radius]
    have := power_pos 60000
    simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
    rw [← Rat.mul_assoc,Rat.mul_comm (power 60000),Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt this),Rat.mul_one]
  refine Rat.le_trans h ?_
  rw [← e]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind only

end Bridge.Forward
