import Bridge.SplitPlanar

namespace Bridge.Correct
open ConvexUnfolding RationalArea SpatialDevelopmentCertificate
open BinaryTarget SectionI Val SectionC DyadicBounds CircuitBounds
open SingleCut Padded Chain Chain.Patch Lean.Grind GuardErrors
open SourceReferenceGradients SourceCurvatureCycle
set_option maxHeartbeats 650000
noncomputable section
open ExtraAngle (beta)
open LineCorrection (a mult k_bounds a_nonneg denominator_pos)
variable {g : Line} {x z : Sample} {b c : Q3} {d ρ r : Rat} {k : Nat}

def factor (g : Line) (k : Nat) := LineCorrection.s (a (Con.squeezeOf k) g.m g.c)

theorem Small.factor_bound (hg : Small g) (k : Nat) :
    0 ≤ factor g k ∧ factor g k ≤ 1 := by
  have l := a_nonneg (Con.squeezeOf k) g.m g.c
  have h := hg.ready k
  have p := denominator_pos l h
  have i := k_bounds l h
  have f : factor g k * (1-LineCorrection.k (a (Con.squeezeOf k) g.m g.c)) =
      1-a (Con.squeezeOf k) g.m g.c := Rat.div_mul_cancel (Rat.ne_of_gt p)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;> grind only

theorem Small.stretch (hg : Small g) (k : Nat) :
    mult (a (Con.squeezeOf k) g.m g.c) ≤ 3 := by
  have l := a_nonneg (Con.squeezeOf k) g.m g.c
  have h := hg.ready k
  have p := denominator_pos l h
  have i := k_bounds l h
  apply Rat.le_of_mul_le_mul_right _ p
  rw [mult,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  grind only

theorem Small.thin (hg : Small g) (eq : b = g.atY (Con.squeezeOf k) b.y)
    (bound : Bounded b.y (3/2)) : Thin (Con.squeezeOf k) b := by
  have h : b.x = 1/2 := congrArg Q3.x eq
  have s := squeezeOf_pos k
  have j := bounded_mul _ _ _ _ hg.slope bound
  have t := hg.intercept
  have w : Bounded (g.m*b.y+g.c) 2 := by unfold Bounded at *; grind only
  have p := hg.factor_bound k
  have e := bounded_mul _ _ _ _ (show Bounded (factor g k) 1 by unfold Bounded; grind only) w
  have u := bounded_scale (Con.squeezeOf k) _ _ (Rat.le_of_lt s) e
  refine ⟨by rw [h]; unfold Bounded; grind only,bounded_mono _ _ _ bound (by decide +kernel),?_⟩
  have F : b.z = Con.squeezeOf k * factor g k * (g.m*b.y+g.c) := congrArg Q3.z eq
  rw [F]
  unfold Bounded at u ⊢
  grind only

structure FacePlane (b c : Q3) (g : Line) (k : Nat) (r : Rat) : Prop where
  small : Small g
  first : b = g.atY (Con.squeezeOf k) b.y
  second : c = g.atY (Con.squeezeOf k) c.y
  order : b.y < c.y
  link : r = LineCorrection.fanArea (Con.squeezeOf k) g.m g.c b.y c.y
  pos : 0 < r
  cert : AreaCertificate ⟨origin,b,c⟩ r

namespace FacePlane
variable (f : FacePlane b c g k r)
include f

theorem upward : 1/4 ≤ (rationalNormal b c r).z := by
  have hb : b.x = 1/2 := congrArg Q3.x f.first
  have hc : c.x = 1/2 := congrArg Q3.x f.second
  have o := f.order
  have l := Rat.mul_le_mul_of_nonneg_left (f.small.stretch k) (show 0 ≤ c.y-b.y by grind only)
  have h := f.link
  unfold LineCorrection.fanArea at h
  apply Rat.le_of_mul_le_mul_right _ f.pos
  have e : (1/r)*r=1 := Rat.div_mul_cancel (Rat.ne_of_gt f.pos)
  have dz : (rationalNormal b c r).z * r = (c.y-b.y)/2 := by
    simp only [rationalNormal,scale3,cross3,hb,hc]
    rw [Rat.mul_comm (1/r),Rat.mul_assoc,e]
    grind only
  rw [dz]
  grind only

theorem lift_formula (inc : g.m*x.1+g.c = x.2) (inc' : g.m*z.1+g.c = z.2) (ρ : Rat) :
    let s := Con.squeezeOf k
    let v := beta x.1 z.1 * (x.2+z.2)
    (target b c (raised s x z ρ) r).height =
      s * (ρ + (1-factor g k)*v) * (rationalNormal b c r).z := by
  intro s v
  have bx : b.x = 1/2 := congrArg Q3.x f.first
  have cx : c.x = 1/2 := congrArg Q3.x f.second
  have bz : b.z = s * factor g k * (g.m*b.y+g.c) := congrArg Q3.z f.first
  have cz : c.z = s * factor g k * (g.m*c.y+g.c) := congrArg Q3.z f.second
  have xw : (raised s x z ρ).z = s*(v+ρ) := rfl
  have wx : (rationalNormal b c r).x =
      -2*s*factor g k*g.c * (rationalNormal b c r).z := by
    simp only [rationalNormal,scale3,cross3,bz,cz,bx,cx]
    grind only
  have wy : (rationalNormal b c r).y =
      -s*factor g k*g.m * (rationalNormal b c r).z := by
    simp only [rationalNormal,scale3,cross3,bz,cz,bx,cx]
    grind only
  rw [target_height,dot3,wx,wy,xw,raised_x,raised_y]
  unfold v
  rw [← inc,← inc']
  grind only

theorem lift_bounds (site : Site x z b c d ρ)
    (inc : g.m*x.1+g.c = x.2) (inc' : g.m*z.1+g.c = z.2) :
    let h := (target b c (raised (Con.squeezeOf k) x z ρ) r).height
    0 < h ∧ h ≤ 4 * Con.squeezeOf k := by
  simp only [f.lift_formula inc inc']
  have i := f.small.factor_bound k
  have u := f.upward
  have hi := (normal_bound f.cert).2.2.2
  have s := squeezeOf_pos k
  have a := site.blend_bounds
  have t := site.lift
  have j := Rat.mul_nonneg (show 0 ≤ 1-factor g k by grind only) a.1
  have q := Rat.mul_le_mul_of_nonneg_right (show 1-factor g k ≤ 1 by grind only) a.1
  have lo := Rat.mul_pos s (show 0 < ρ+(1-factor g k)*(beta x.1 z.1*(x.2+z.2)) by grind only)
  have l := Rat.mul_le_mul_of_nonneg_left
    (show ρ+(1-factor g k)*(beta x.1 z.1*(x.2+z.2)) ≤ 2 by grind only) (Rat.le_of_lt s)
  have w := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt lo)
  exact ⟨Rat.mul_pos lo (by grind only), by grind only⟩

end FacePlane
end
end Bridge.Correct
