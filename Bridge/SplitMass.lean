import Bridge.SplitSupport

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

theorem square_target (two : 2 ≤ d.labels.length) : T d < B d * B d := by
  have sum (xs : List (Point d)) (h : ∀ x ∈ xs, x ∈ rest d) :
      (xs.map (w d)).sum ≤ 2*xs.length*B d := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have one := (rest_cost d x (h x (by simp))).2.2
      have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul]
      omega
  have m : M d ≤ 2*count d*B d := by
    rw [← middle]
    exact Nat.le_trans (sum _ (fun _ h => h)) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (show (rest d).length ≤ count d by have := rest_length d; omega)))
  have a := (Padded.range d two).2
  have pos : 0 < d.B := by unfold Problem.B; omega
  have bits : d.B < 2^Dimension.D d.B (n0 d) :=
    (Nat.log2_lt (by omega)).mp (by rw [Dimension.D_eq]; omega)
  rw [width] at m a ⊢
  rw [← Nat.pow_two]
  exact (LoadScale.size _ _ _ _ _ (by rw [Dimension.D_eq]; omega) pos bits (width d).symm m a).1

theorem big : 2^540 ≤ B d := by
  have h1 : 1 ≤ d.B := by unfold Problem.B; omega
  have lo := Nat.mul_le_mul_left (σ d) h1
  rw [Nat.mul_one] at lo
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 540 ≤ Dimension.D d.B (n0 d) by rw [Dimension.D_eq]; omega)) lo

theorem pair_weight (l : ι × Bool) : B d ≤ 2*w d (.P l) ∧ B d ≤ 2*w d (.Q l) := by
  have part : d.weight l ≤ d.W := by
    have mem : d.weight l ∈ d.labels.map d.weight :=
      List.mem_map.mpr ⟨l,d.label_mem l,rfl⟩
    obtain ⟨pre,post,e⟩ := List.append_of_mem mem
    rw [Problem.W,e,List.sum_append,List.sum_cons]
    omega
  have gap : d.B ≤ 2*(d.B-d.weight l) := by unfold Problem.B; omega
  have scaled := Nat.mul_le_mul_left (σ d) gap
  rw [Nat.mul_left_comm (σ d) 2] at scaled
  exact ⟨by change B d ≤ 2*B d; omega,scaled⟩

theorem mass_pair (fine : Precision d p q L) {v : Point d} (mem : v ∈ column d)
    (high : B d ≤ 2*w d v) :
    (B d:Rat)*unit d/16 ≤ scale q * scale q * preliminary d p v := by
  have lo := (preliminary_close d fine.two fine.fine v mem).1
  have half : B d ≤ halfUnits d v := Nat.le_trans high (Nat.le_add_right _ _)
  have hb := Rat.natCast_le_natCast.mpr half
  have r := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt (unit_pos d))
  have qr : radius q ≤ 1/2 :=
    Rat.le_trans (radius_mono 1 q (by have := fine.scale; omega)) (by decide +kernel)
  have sc : 1/2 ≤ scale q := by unfold scale; grind only
  have one := Rat.natCast_le_natCast.mpr (show 1 ≤ B d from B_pos d)
  rw [Rat.natCast_ofNat] at one
  have v1 := Rat.mul_le_mul_of_nonneg_right one (Rat.le_of_lt (unit_pos d))
  have v2 := Rat.mul_le_mul_of_nonneg_right qr (Rat.le_of_lt (unit_pos d))
  unfold targetMass at lo
  have pos := unit_pos d
  have low : (B d:Rat)*unit d/4 ≤ preliminary d p v := by grind only
  have pos' : 0 ≤ preliminary d p v := by grind only
  have a := Rat.mul_le_mul_of_nonneg_right sc pos'
  have b := Rat.mul_le_mul_of_nonneg_right sc
    (Rat.mul_nonneg (Rat.le_of_lt (compression d fine).1) pos')
  grind only

end
end Bridge.Roof
