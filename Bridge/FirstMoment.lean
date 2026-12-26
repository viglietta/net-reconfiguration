import Bridge.CertifiedPatch

namespace Bridge.Chain
open ConvexUnfolding SingleCut Plan Padded
open SectionC SectionC.SourcePlacement SectionC.DyadicBounds
open SectionI SectionI.ReliefSelection
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 550000
variable {ι : Type} (d : Problem ι) {p q L : Nat}

theorem grid_floor (p : Nat) (x y : Rat) (ks : List Rat) (pos : ∀ k ∈ ks, 0 ≤ k)
    (room : x + (ks.length:Rat)*radius p ≤ y) : x*ks.sum ≤ moment (grid p y ks) := by
  induction ks generalizing y with
  | nil => simp [moment,grid]
  | cons k ks ih =>
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at room
    have := Rat.mul_nonneg (show (0:Rat) ≤ (ks.length:Rat) from Rat.natCast_nonneg) (radius_nonneg p)
    have := radius_nonneg p
    have h := ih (y-radius p) (fun v m => pos v (List.mem_cons_of_mem k m)) (by grind only)
    have := Rat.mul_le_mul_of_nonneg_right (by grind only : x ≤ y) (pos k List.mem_cons_self)
    rw [grid,moment_cons,List.sum_cons]
    dsimp only
    grind only

theorem grid_size (fine : Precision d p q L) :
    (((column d).map (targetMass d)).length:Rat)*radius p ≤ radius q := by
  have prec := fine.fine
  let b := 2*count d
  have h : (column d).length ≤ 2^b :=
    Nat.le_trans (size d) (Nat.le_trans (by unfold b; omega : count d ≤ b) (Nat.le_of_lt Nat.lt_two_pow_self))
  have cap : ((column d).length:Rat) ≤ power b := by unfold power; exact_mod_cast h
  rw [List.length_map]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right cap (radius_nonneg p)) ?_
  have le := radius_mono (b+q) p (by unfold b; omega)
  have u := Rat.mul_le_mul_of_nonneg_left le (power_nonneg b)
  rw [radius_plus,← Rat.mul_assoc,power_radius,Rat.one_mul] at u
  exact u

theorem first_precision (fine : Precision d p q L) (big : 2*count d+2000 ≤ L) :
    10000000*radius q ≤ centerY*unit d ∧ radius q ≤ centerY := by
  have scale := fine.scale
  have le := radius_mono (240+(2*count d+600)) q (by omega)
  rw [radius_plus] at le
  have c : 10000000*radius 240 ≤ centerY := by decide +kernel
  have a := Rat.mul_le_mul_of_nonneg_right c (radius_nonneg (2*count d+600))
  have b := Rat.mul_le_mul_of_nonneg_left (Cuts.unit_lower fine.two) (Rat.le_of_lt fixed_center_bounds.1)
  exact ⟨by grind only,Rat.le_trans (radius_mono 240 q (by omega)) (by decide +kernel)⟩

theorem first_round (fine : Precision d p q L) (big : 2*count d+2000 ≤ L) :
    let k := c p (provisional d p)
    0 ≤ k ∧ 0 ≤ centerY*(3*radius 600)-2*k*k ∧
      centerY*(3*radius 600)-2*k*k ≤ 7*radius q := by
  intro k
  have h : ∀ v ∈ (column d).map (targetMass d), 0 ≤ v := by
    intro v m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact Rat.le_trans (Rat.le_of_lt (unit_pos d)) (minimum d a ma)
  have lo := grid_floor p (centerY-radius q) centerY _ h (by have := grid_size d fine; grind only)
  have hi := grid_moment p centerY _ h
  rw [total d] at lo hi
  have n := (first_precision d fine big).2
  have s : 0 < 3*radius 600 := by decide +kernel
  have low := Rat.mul_nonneg (show 0 ≤ centerY-radius q by grind only) (Rat.le_of_lt s)
  have top : centerY*(3*radius 600) ≤ 2 := by decide +kernel
  have err := Rat.mul_le_mul_of_nonneg_left (show 3*radius 600 ≤ 1 by decide +kernel) (radius_nonneg q)
  have r := radius_mono q p (by have := fine.fine; omega)
  obtain ⟨i,j,w⟩ := c_error p (provisional d p) (Rat.le_trans low lo) (Rat.le_trans hi top)
  unfold k provisional at *
  exact ⟨i,by grind only,by grind only⟩

end
end Bridge.Chain
