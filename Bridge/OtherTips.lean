import Bridge.UpperFaces

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain.Faces ExtraAngle Lean.Grind
set_option maxHeartbeats 400000

def delta (f g : Facet) (p : Q3) := signedSide f p - signedSide g p

variable {f g : Facet} {x z y : Sample} {ρ : Rat}

theorem difference (hf : f.normal.z = 1) (hg : g.normal.z = 1) (x z : Sample) :
    delta f g (samplePoint x) - delta f g (samplePoint z) =
      (x.1-z.1)*(f.normal.y-g.normal.y) := by
  simp only [delta,signedSide,dot3,sub3,samplePoint,hf,hg]
  grind only

theorem interpolate (hf : f.normal.z = 1) (hg : g.normal.z = 1) (x z : Sample) (ρ : Rat) :
    delta f g (Chain.Faces.tip x z ρ) = alpha x.1 z.1*delta f g origin +
      beta x.1 z.1*(delta f g (samplePoint x)+delta f g (samplePoint z)) := by
  have eq : alpha x.1 z.1 + 2*beta x.1 z.1 = 1 := by unfold beta; grind only
  simp only [delta,signedSide,dot3,sub3,samplePoint,origin,Chain.Faces.tip,ExtraAngle.extra,ExtraAngle.L,ExtraAngle.column,ExtraAngle.scale,ExtraAngle.add,hf,hg]
  grind only

structure Across (g : Facet) (x z : Sample) (ρ : Rat) (a b u : Q3) : Prop where
  height : g.normal.z = 1
  atTip : signedSide g (Chain.Faces.tip x z ρ) = 0
  first : signedSide g a = 0
  second : signedSide g b = 0
  below : signedSide g u < 0

private theorem product_neg {a b : Rat} (p : 0 < a) (n : b < 0) : a*b < 0 := by
  have := Rat.mul_pos p (show 0 < -b by grind only)
  grind only

private theorem past (u v w a b c s : Rat) (lo : u < v) (hi : v < w)
    (e : b-a = (v-u)*s) (d : c-b = (w-v)*s) (ha : 0 < a) (hb : b ≤ 0) :
    c < 0 := by
  have neg : s < 0 := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_nonneg (show 0 ≤ v-u by grind only) (show 0 ≤ s by grind only)
    grind only
  have := product_neg (show 0 < w-v by grind only) neg
  grind only

theorem other_tip (hf : f.normal.z = 1) (gap : z.1 < x.1)
    (ha : 0 < alpha x.1 z.1) (hb : 0 < beta x.1 z.1)
    (left : signedSide f origin ≤ 0) (anchor : signedSide f (samplePoint y) = 0)
    (cross :
      (y.1 < z.1 ∧ signedSide f (samplePoint z) ≤ 0 ∧
       Across g x z ρ origin (samplePoint z) (samplePoint y)) ∨
      (x.1 < y.1 ∧ signedSide f (samplePoint x) ≤ 0 ∧
       Across g x z ρ origin (samplePoint x) (samplePoint y))) :
    signedSide f (Chain.Faces.tip x z ρ) < 0 := by
  have finish (hg : g.normal.z = 1) (top : signedSide g (Chain.Faces.tip x z ρ) = 0)
      (l : signedSide g origin = 0)
      (h : delta f g (samplePoint x)+delta f g (samplePoint z) < 0) :
      signedSide f (Chain.Faces.tip x z ρ) < 0 := by
    have lo : delta f g origin ≤ 0 := by unfold delta; grind only
    have one := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt ha)
    have two := product_neg hb h
    have m := interpolate hf hg x z ρ
    unfold delta at m one two
    grind only
  rcases cross with ⟨low,hz,gz⟩|⟨high,hx,gx⟩
  · have a : 0 < delta f g (samplePoint y) := by unfold delta; have := gz.below; grind only
    have b : delta f g (samplePoint z) ≤ 0 := by unfold delta; have := gz.second; grind only
    have c := past _ _ _ _ _ _ _ low gap (difference hf gz.height z y)
      (difference hf gz.height x z) a b
    exact finish gz.height gz.atTip gz.first (by grind only)
  · have a : 0 < delta f g (samplePoint y) := by unfold delta; have := gx.below; grind only
    have b : delta f g (samplePoint x) ≤ 0 := by unfold delta; have := gx.second; grind only
    have d := difference hf gx.height x y
    have e := difference hf gx.height z x
    have c := past (-y.1) (-x.1) (-z.1) _ _ (delta f g (samplePoint z))
      (g.normal.y-f.normal.y) (by grind only) (by grind only)
      (by grind only) (by grind only) a b
    exact finish gx.height gx.atTip gx.first (by grind only)

theorem opposite_tip (hf : f.normal.z = 1) (gap : z.1 < x.1)
    (ha : 0 < alpha x.1 z.1)
    (right : signedSide f port = 0)
    (hx : signedSide f (samplePoint x) = 0) (hz : signedSide f (samplePoint z) = 0)
    (base : Across g x z ρ (samplePoint x) (samplePoint z) port) :
    signedSide f (Chain.Faces.tip x z ρ) < 0 := by
  have a : delta f g (samplePoint x) = 0 := by unfold delta; have := base.first; grind only
  have b : delta f g (samplePoint z) = 0 := by unfold delta; have := base.second; grind only
  have pos : 0 < delta f g port := by unfold delta; have := base.below; grind only
  have d := difference hf base.height x z
  have y : f.normal.y = g.normal.y := by grind
  have e : delta f g port + delta f g origin = 2 * delta f g (samplePoint x) := by
    simp only [delta,signedSide,dot3,sub3,port,origin,samplePoint,hf,base.height,y]
    grind only
  have neg := product_neg ha (show delta f g origin < 0 by grind only)
  have m := interpolate hf base.height x z ρ
  rw [a,b] at m
  have := base.atTip
  unfold delta at m neg
  grind only

end Bridge.Roof
