import ConvexUnfolding.Nets.TheoremT.Body6

namespace Bridge.GuardBudget
open ConvexUnfolding SectionI.TheoremT SectionC.DyadicBounds
set_option maxHeartbeats 500000

def bits (a : Nat) := 9*a + 10

variable {a F : Nat}
theorem remainder (count : (F : Rat) ≤ power a) :
    let p := power a
    cornerE2 (p*p) (p*p) p p p p F ≤ power (bits a) := by
  intro p
  have hp : PB p a := pb_pow a
  have hf : PB F a := ⟨Rat.natCast_nonneg,count⟩
  have sq := pb_mul hp hp
  have part := pb_mul hf (pb_add (2*a) sq sq)
  have q := pb_mul pb_2 (pb_mul hp (pb_add (6*a+2) (pb_mul part part) (pb_mul hf sq)))
  have mid := pb_mul (pb_add a hp hp) (pb_add (7*a+4) (pb_mul hp (pb_mul hf sq)) q)
  have c := pb_mul (pb_add a hf pb_one)
    (pb_add (8*a+7) (pb_add (8*a+6) (pb_mul hp q) mid) sq)
  exact (pb_mono _ c (by unfold bits; omega)).2

theorem speed (count : (F : Rat) ≤ power a) :
    let p := power a
    ((F : Rat)+1)*(p*(p*((F : Rat)*(p*p)))+p*p) ≤ power (bits a) := by
  intro p
  have hp : PB p a := pb_pow a
  have hf : PB F a := ⟨Rat.natCast_nonneg,count⟩
  have sq := pb_mul hp hp
  have c := pb_mul (pb_add a hf pb_one)
    (pb_add (5*a) (pb_mul hp (pb_mul hp (pb_mul hf sq))) sq)
  exact (pb_mono _ c (by unfold bits; omega)).2

theorem small {d : Nat} {t : Rat} (count : (F : Rat) ≤ power a)
    (ht : 0 ≤ t) (tiny : t ≤ radius (bits a + bits a + d + 10)) :
    let p := power a
    (F : Rat) * (t * (p*p) + p * (p * (t*t))) ≤ 1 := by
  intro p
  have t1 := Rat.le_trans tiny (radius_le_one _)
  have tt : t*t ≤ t := by simpa using Rat.mul_le_mul_of_nonneg_left t1 ht
  have hp : PB p a := pb_pow a
  have hf : PB F a := ⟨Rat.natCast_nonneg,count⟩
  have sq := pb_mul hp hp
  have e := pb_mul hf (pb_add (2*a) sq sq)
  have bound := (pb_mono (bits a+bits a+d+10) e (by unfold bits; omega)).2
  have scale := Rat.mul_le_mul_of_nonneg_left bound ht
  have prune := Rat.mul_le_mul_of_nonneg_left tt (pb_mul hf sq).1
  have final := Rat.mul_le_mul_of_nonneg_right tiny (power_nonneg (bits a+bits a+d+10))
  rw [radius_power] at final
  grind only

theorem error {t : Rat} (count : (F : Rat) ≤ power a)
    (ht : 0 ≤ t) (t1 : t ≤ 1) :
    let p := power a
    cornerE t (p*p) (p*(p*(t*t))) p p p (p*(t*t)) F ≤ t*t*power (bits a) := by
  intro p
  have hp : 0 ≤ p := power_nonneg _
  have hp2 := Rat.mul_nonneg hp hp
  have tt := Rat.mul_nonneg ht ht
  have hpt := Rat.mul_nonneg hp tt
  have h := cornerE_le t (p*p) (p*(p*(t*t))) p p p (p*(t*t)) (p*p) p F ht t1 hp2
    (Rat.mul_nonneg hp hpt) hp hp hp hpt hp2 hp (by rw [Rat.mul_assoc]; exact Rat.le_refl) Rat.le_refl
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (remainder count) tt)

end Bridge.GuardBudget
