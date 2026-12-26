import Bridge.SplitMass

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}
open ExtraAngle (alpha beta)
open SourcePlacement
set_option exponentiation.threshold 1024

def tilt (x z ρ : Rat) : Rat := ρ/((x-z)*beta x z)

theorem tilt_square {x z ρ : Rat} (gap : 0 < x-z) (small : x-z ≤ 1/4) :
    4*tilt x z ρ*tilt x z ρ = Split.charge x z ρ := by
  obtain ⟨al,be,_⟩ := Split.denominator gap small
  have bp : 0 < beta x z := by grind only
  have nz := Rat.ne_of_gt (Rat.mul_pos gap bp)
  have den := Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos gap al) bp) bp)
  have e := Rat.div_mul_cancel (a:=ρ) nz
  have t := Rat.div_mul_cancel (a:=ρ*ρ) den
  unfold tilt Split.charge Split.denom
  unfold ExtraAngle.alpha at *
  grind

theorem tilt_size (fine : Precision d p q L) (l : ι × Bool) :
    let x := ordinate d p (.P l)
    let z := ordinate d p (.Q l)
    let ρ := rise d p q l
    0 < ρ ∧ 0 < tilt x z ρ ∧ tilt x z ρ * tilt x z ρ ≤ unit d := by
  intro x z ρ
  have gap : x-z = radius p := split_gap d l
  have rp := radius_pos p
  have sm : radius p ≤ 1/4 := Rat.le_trans
    (radius_mono 2 p (by have := fine.fine; omega)) (by decide +kernel)
  have lo := precision_bound (LoadScale.positive (M d) (A d) (h d))
    (bound_T d fine.two) fine.fine
  change 100*radius p < centerY/2*(radius q*unit d) at lo
  have lower : 40*radius p < unit d := by
    have wp := unit_pos d
    have w := Rat.mul_pos (radius_pos q) wp
    have r := Rat.mul_le_mul_of_nonneg_right (radius_le_one q) (Rat.le_of_lt wp)
    have a := Rat.mul_le_mul_of_nonneg_right (show centerY/2 ≤ 1 by decide +kernel)
      (Rat.le_of_lt w)
    grind only
  obtain ⟨height,_,k,_⟩ := Split.rounded gap sm lower (unit_le d)
  obtain ⟨s,b⟩ := compression d fine
  obtain ⟨_,be,_⟩ := Split.denominator (x:=x) (z:=z) (by grind only) (by grind only)
  have base := Rat.mul_pos (show 0 < x-z by grind only) (show 0 < beta x z by grind only)
  have eq := tilt_square (x:=x) (z:=z) (ρ:=Split.lift x z (unit d) p)
    (by grind only) (by grind only)
  have pos : 0 < ρ := Rat.mul_pos s height
  have up : ρ ≤ Split.lift x z (unit d) p := by
    have bound := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt height)
    change scale q * Split.lift x z (unit d) p ≤ _
    grind only
  have pos' : 0 < tilt x z ρ := Rat.mul_pos pos (Rat.inv_pos.mpr base)
  have t : tilt x z ρ ≤ tilt x z (Split.lift x z (unit d) p) :=
    Rat.mul_le_mul_of_nonneg_right up (Rat.le_of_lt (Rat.inv_pos.mpr base))
  have a := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt pos')
  have b' := Rat.mul_le_mul_of_nonneg_right t (Rat.le_trans (Rat.le_of_lt pos') t)
  exact ⟨pos,pos',by have := unit_pos d; grind only⟩

theorem tilt_margin {s : Rat} (two : 2 ≤ d.labels.length)
    (pos : 0 < s) (sq : s*s ≤ unit d) :
    8*radius 353*s < (B d:Rat)*unit d/16 := by
  have mass := unit_pos d
  have lo := Rat.mul_pos (Rat.natCast_pos.mpr (B_pos d)) mass
  have big' := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (square_target d two))
  rw [Rat.natCast_mul] at big'
  have r := Rat.mul_le_mul_of_nonneg_right big' (Rat.le_of_lt (Rat.mul_pos mass mass))
  have hi := Rat.mul_le_mul_of_nonneg_right sq (Rat.le_of_lt (radius_pos 600))
  have c : unit d * (T d:Rat) * unit d = radius 600 * unit d := by rw [unit_T]
  have e := radius_plus 300 300
  have eq : radius 600 * (s*s) = (radius 300*s)*(radius 300*s) := by
    rw [show radius 600 = _ from e]
    grind only
  have main : radius 300*s ≤ (B d:Rat)*unit d := by
    apply Classical.byContradiction
    intro h
    have lt : (B d:Rat)*unit d < radius 300*s := by grind only
    have l := Rat.mul_lt_mul_of_pos_left lt lo
    have l' := Rat.mul_lt_mul_of_pos_right lt (show 0 < radius 300*s by grind only)
    grind only
  have a := Rat.mul_lt_mul_of_pos_right (show 128*radius 353 < radius 300 by decide +kernel) pos
  grind only

theorem intercept_margin {s y : Rat} (sq : s*s ≤ unit d) (lo : centerY/2 < y) :
    (4*s)*(4*s) < 2*y*((B d:Rat)*unit d/16) := by
  have b := Rat.natCast_le_natCast.mpr (big d)
  have high : 256 < centerY*((2^540:Nat):Rat) := by decide +kernel
  have w := unit_pos d
  have c := Rat.mul_le_mul_of_nonneg_left b
    (Rat.le_of_lt (show 0 < centerY by decide +kernel))
  have v := Rat.mul_lt_mul_of_pos_right lo (Rat.natCast_pos.mpr (B_pos d))
  have e := Rat.mul_lt_mul_of_pos_right (show 256 < 2*y*(B d:Rat) by grind only) w
  grind only

end
end Bridge.Roof
