import ConvexUnfolding.Polyhedron.DyadicBounds

namespace Bridge.Disk

open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds

theorem amplitude {T : Rat} (n q : Nat) (pos : 0 < T) (hi : T ≤ power n)
    (range : q ≤ 800) : radius (n+800) ≤ (1/T)/power q := by
  have tp := power_pos q
  have mp := Rat.mul_pos pos tp
  have mid := Rat.mul_le_mul_of_nonneg_right hi (power_nonneg q)
  have endp := Rat.mul_le_mul_of_nonneg_left (power_mono q 800 range) (power_nonneg n)
  have bound : T*power q ≤ power (n+800) := by rw [power_add]; exact Rat.le_trans mid endp
  have step := (positive_inverse_bound _ _ mp bound).2
  rw [show 1/T/power q = 1/(T*power q) by grind]
  exact step

theorem square_reserve {r : Rat} (n : Nat) (big : radius (n+800) ≤ r.abs) :
    radius (n+n+2036) ≤ r*r/power 436 := by
  let z := radius (n+800)
  have low : z*z ≤ r*r := by
    have s := Rat.mul_le_mul_of_nonneg_right big (radius_nonneg (n+800))
    have t := Rat.mul_le_mul_of_nonneg_left big (Rat.abs_nonneg (x:=r))
    have eq : r.abs*r.abs = r*r := by
      by_cases h : 0 ≤ r
      · rw [Rat.abs_of_nonneg h]
      · rw [← Rat.abs_neg,Rat.abs_of_nonneg (show 0 ≤ -r by grind)]
        grind
    rw [eq] at t
    exact Rat.le_trans s t
  have prod : radius (n+n+2036)*power 436 = z*z := by
    have same : n+n+2036 = n+800+(n+800)+436 := by omega
    rw [same]
    unfold z radius
    rw [power_add,power_add (n+800) (n+800)]
    have p := power_ne_zero (n+800)
    have q := power_ne_zero 436
    grind
  have le : radius (n+n+2036)*power 436 ≤ r*r := by rw [prod]; exact low
  have mid := Rat.mul_le_mul_of_nonneg_right le (radius_nonneg 436)
  rw [Rat.mul_assoc, power_radius, Rat.mul_one] at mid
  simpa only [radius, Rat.div_def, Rat.one_mul] using mid

end Bridge.Disk
