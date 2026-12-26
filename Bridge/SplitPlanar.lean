import Bridge.ProjectionBudget

namespace Bridge.Correct
open ConvexUnfolding RationalArea SpatialDevelopmentCertificate
open BinaryTarget SectionI Val SectionC DyadicBounds CircuitBounds
open SingleCut Padded Chain Chain.Patch Lean.Grind GuardErrors
open SourceReferenceGradients SourceCurvatureCycle
set_option maxHeartbeats 650000
noncomputable section
open ExtraAngle (beta)
open SourcePlacement

def raised (s : Rat) (x z : Sample) (ρ : Rat) := squeeze s (Faces.tip x z ρ)

theorem raised_x (s : Rat) (x z : Sample) (ρ : Rat) :
    (raised s x z ρ).x = beta x.1 z.1 := by
  change (ExtraAngle.extra x.1 z.1).1 = _
  rw [(ExtraAngle.projection _ _).1,beta,ExtraAngle.alpha]
  grind

theorem raised_y (s : Rat) (x z : Sample) (ρ : Rat) :
    (raised s x z ρ).y = beta x.1 z.1*(x.1+z.1) := by
  change (ExtraAngle.extra x.1 z.1).2 = _
  rw [(ExtraAngle.projection _ _).2,beta,ExtraAngle.alpha]
  grind

structure Site (x z : Sample) (b c : Q3) (d ρ : Rat) : Prop where
  left : Roof.zone x
  right : Roof.zone z
  pos : 0 < d
  unit : d ≤ 1
  sep : x.1-z.1 = d
  high : c.x = 1/2
  low : b.x = 1/2
  top : Bounded (c.y-x.1) (d/16)
  bottom : Bounded (b.y-z.1) (d/16)
  lift : 0 < ρ ∧ ρ ≤ 1

namespace Site
variable {x z : Sample} {b c : Q3} {d ρ : Rat} (f : Site x z b c d ρ)
include f

theorem beta_range : 3/8 ≤ beta x.1 z.1 ∧ beta x.1 z.1 ≤ 1/2 := by
  have a := f.pos
  have h := f.unit
  unfold beta ExtraAngle.alpha
  rw [f.sep]
  grind

theorem ordinates : Bounded b.y (3/2) ∧ Bounded c.y (3/2) := by
  obtain ⟨⟨hx,xr,_⟩,⟨hz,zr,_⟩,_,lim,_,_,_,⟨l,h⟩,⟨l',h'⟩,_⟩ := f
  have : 0 < centerY ∧ centerY ≤ 1 := by decide +kernel
  unfold Bounded
  grind only

theorem blend_bounds :
    0 ≤ beta x.1 z.1 * (x.2+z.2) ∧ beta x.1 z.1 * (x.2+z.2) ≤ 1 := by
  obtain ⟨_,_,px,hx⟩ := f.left
  obtain ⟨_,_,pz,hz⟩ := f.right
  have h := radius_le_one 353
  have a := Rat.mul_le_mul_of_nonneg_right f.beta_range.1 (show 0 ≤ x.2+z.2 by grind only)
  have u := Rat.mul_le_mul_of_nonneg_right f.beta_range.2 (show 0 ≤ x.2+z.2 by grind only)
  grind only

theorem thin_raised {s : Rat} (hs : 0 < s) : Thin s (raised s x z ρ) := by
  have ⟨l,h⟩ := f.beta_range
  have ⟨hx,xr,_⟩ := f.left
  have ⟨hz,zr,_⟩ := f.right
  have : 0 < centerY ∧ centerY ≤ 1 := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · rw [raised_x]
    unfold Bounded
    grind only
  · rw [raised_y]
    have a := Rat.mul_nonneg (show 0 ≤ beta x.1 z.1 by grind only) (show 0 ≤ x.1+z.1 by grind only)
    have u := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ x.1+z.1 by grind only)
    unfold Bounded
    grind only
  · have u := f.blend_bounds
    have r := f.lift
    rw [Rat.mul_comm 2]
    exact bounded_scale s (beta x.1 z.1 * (x.2+z.2)+ρ) 2 (Rat.le_of_lt hs)
      (by unfold Bounded; grind only)

theorem planar (s : Rat) (i : Fin 3) : d*d/16 ≤ (shadow b c (raised s x z ρ) i).z := by
  have ⟨l,h⟩ := f.beta_range
  have ⟨a,a'⟩ := f.top
  have ⟨e,e'⟩ := f.bottom
  have sep := f.sep
  have lo := f.pos
  have dd := Rat.mul_pos lo lo
  have hi := f.unit
  have u := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt lo)
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · have g := Rat.mul_le_mul_of_nonneg_right (show 7*d/8 ≤ c.y-b.y by grind only) (Rat.le_of_lt lo)
    simp only [shadow,Apex.cyclic,cross3,sub3,raised_x,raised_y,f.high,f.low,beta,ExtraAngle.alpha]
    rw [sep]
    grind only
  · have g := Rat.mul_le_mul_of_nonneg_left (show 7*d/16 ≤ c.y-(x.1+z.1)/2 by grind only)
      (show 0 ≤ beta x.1 z.1 by grind only)
    have v := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt lo)
    simp only [shadow,Apex.cyclic,cross3,sub3,raised_x,raised_y,f.high,origin]
    grind only
  · have g := Rat.mul_le_mul_of_nonneg_left (show 7*d/16 ≤ (x.1+z.1)/2-b.y by grind only)
      (show 0 ≤ beta x.1 z.1 by grind only)
    have v := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt lo)
    simp only [shadow,Apex.cyclic,cross3,sub3,raised_x,raised_y,f.low,origin]
    grind only
end Site
end
end Bridge.Correct
