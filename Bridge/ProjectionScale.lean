import Bridge.ProjectionBudget

namespace Bridge.Correct
open ConvexUnfolding RationalArea SpatialDevelopmentCertificate
open BinaryTarget SectionI Val SectionC DyadicBounds CircuitBounds
open SingleCut Padded Chain Chain.Patch Lean.Grind GuardErrors
open SourceReferenceGradients SourceCurvatureCycle
set_option maxHeartbeats 650000
noncomputable section
variable {b c w : Q3} {r : Rat} {p k A : Nat}

theorem schedule_tiny (h : 2*p+16 ≤ k) :
    65536 * Con.squeezeOf k ≤ radius p * radius p := by
  change 65536 * radius k ≤ _
  have a := radius_mono _ _ h
  rw [show 2*p+16 = p+p+16 by omega,radius_plus,radius_plus,
      show radius 16 = 1/65536 by decide +kernel] at a
  grind only

theorem schedule_dev (h : A+p+4 ≤ 4*k) : deviation A k ≤ radius (p+4) := by
  rw [deviation,t_eq,← radius_plus]
  have m := radius_mono (p+4+A) (2*k+2*k) (by omega)
  have l := Rat.mul_le_mul_of_nonneg_right m (power_nonneg A)
  rw [radius_plus (p+4),Rat.mul_assoc,radius_power] at l
  grind only

theorem dev_pos (A k : Nat) : 0 < deviation A k :=
  Rat.mul_pos (power_pos A) (fourth_pos k)

namespace Margins
variable (m : Margins b c w r (Con.squeezeOf k) (radius p))
include m

theorem ratio_scale (i : Fin 3) :
    1 ≤ (power (p+p+9) * Con.squeezeOf k) * (target b c w r).r i := by
  let D := target b c w r
  have v : D.r i * D.height = r * D.weight i :=
    Rat.div_mul_cancel (Rat.ne_of_gt m.height.1)
  have l : radius p * radius p / 128 ≤ r*D.weight i := m.lower i
  have h := Rat.mul_le_mul_of_nonneg_left m.height.2 (Rat.le_of_lt (m.ready.r_pos i))
  have z : radius (p+p) ≤ 512 * Con.squeezeOf k * D.r i := by
    rw [radius_plus]
    unfold D at v l ⊢
    grind only
  have e := Rat.mul_le_mul_of_nonneg_right z (power_nonneg (p+p))
  rw [radius_power] at e
  rw [power_add (p+p),show power 9 = 512 by decide +kernel]
  unfold D at e
  grind only

omit m in
private theorem square_le {x y : Rat} (lo : 0 ≤ x) (hi : x ≤ y) : x*x ≤ y*y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hi lo)
    (Rat.mul_le_mul_of_nonneg_left hi (Rat.le_trans lo hi))

theorem x_scale (i : Fin 3) :
    let D := target b c w r
    Apex.x (D.r i) (D.e i) ≤ power (4*p+24)*t k := by
  intro D
  have g := m.ratio_scale i
  have lim := square_le (by decide : (0:Rat) ≤ 1) g
  have e := m.chord i
  have rp := m.ready.r_pos i
  have pos := Rat.mul_pos rp rp
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Apex.x,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  rw [show 4*p+24 = (p+p+9)+(p+p+9)+6 by omega,power_add,
      power_add (p+p+9),show power 6 = 64 by decide +kernel,t]
  unfold D
  grind only

theorem ratio_precision (i : Fin 3) :
    let D := target b c w r
    Apex.x (D.r i) (D.e i) * Apex.x (D.r i) (D.e i) ≤ 16*deviation (8*p+48) k := by
  intro D
  have pos := Apex.x_nonneg (m.ready.r_pos i) ((target b c w r).e_nonnegative i)
  have h := square_le pos (m.x_scale i)
  have nn := Rat.mul_nonneg pos pos
  rw [deviation,show 8*p+48 = 4*p+24+(4*p+24) by omega,power_add (4*p+24)]
  unfold D
  grind only
end Margins

theorem reserve_apex (h : 8*p+80 ≤ A) (k : Nat) :
    6 * deviation (8*p+48) k ≤ deviation A k := by
  have r := power_mono (8*p+48+3) A (by omega)
  rw [power_add (8*p+48),show power 3 = 8 by decide +kernel] at r
  have e := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt (fourth_pos k))
  have a := dev_pos (8*p+48) k
  unfold fourth at e
  unfold deviation at a ⊢
  grind only

end
end Bridge.Correct
