import Bridge.Bend

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SourcePlacement SourceReferencePlanes SourceChainSupport
open ExtraAngle (alpha beta)
set_option maxHeartbeats 480000
variable {x z : Sample} {ρ : Rat}

def highFace (x z : Sample) (ρ : Rat) : Stars.Face :=
  (samplePoint x,origin,Faces.tip x z ρ)
def lowFace (x z : Sample) (ρ : Rat) : Stars.Face :=
  (origin,samplePoint z,Faces.tip x z ρ)
def midFace (x z : Sample) (ρ : Rat) : Stars.Face :=
  (samplePoint z,samplePoint x,Faces.tip x z ρ)

structure Gap (x z : Sample) (ρ : Rat) : Prop where
  lower : 0 < x.1-z.1
  upper : x.1-z.1 ≤ 1/4
  raised : 0 < ρ

theorem Gap.signed (h : Gap x z ρ) (p : Q3) :
    let s := tilt x.1 z.1 ρ
    let base := leftValue (edgeGradient x z) p
    signedSide (plane (highFace x z ρ)) p = base - s*(2*x.1*p.x-p.y) ∧
    signedSide (plane (lowFace x z ρ)) p = base - s*(p.y-2*z.1*p.x) ∧
    signedSide (plane (midFace x z ρ)) p = base + (ρ/alpha x.1 z.1)*(2*p.x-1) := by
  obtain ⟨a,b,_⟩ := Split.denominator h.lower h.upper
  have gap := h.lower
  have ne : x.1 ≠ z.1 := by grind only
  obtain ⟨i,j,k⟩ := Faces.children x z ρ (Rat.ne_of_gt gap) (Rat.ne_of_gt a) (by grind only)
  have e := graph_left x z ne
  obtain ⟨v,w⟩ := edgeGradient_incidence x z ne
  simp only [signedSide,plane,highFace,lowFace,midFace,dot3,sub3,i,j,k,e,leftGradient]
  simp only [origin,samplePoint,ExtraAngle.add,ExtraAngle.scale,Split.xGrad,Split.zGrad,
    Split.lGrad,tilt,leftValue]
  grind only

theorem Gap.positive (h : Gap x z ρ) :
    ccw (highFace x z ρ) ∧ ccw (lowFace x z ρ) ∧ ccw (midFace x z ρ) := by
  obtain ⟨a,b,_⟩ := Split.denominator h.lower h.upper
  have l := Rat.mul_pos h.lower a
  have m := Rat.mul_pos h.lower (show 0 < beta x.1 z.1 by grind only)
  obtain ⟨i,j,k⟩ := Faces.areas x z ρ
  simp only [ccw,highFace,lowFace,midFace,i,j,k]
  grind only

theorem Gap.ports (h : Gap x z ρ) (x0 : 0 < x.1) (z1 : z.1 ≤ 1)
    (margin : 4*tilt x.1 z.1 ρ < -(edgeGradient x z).1) :
    signedSide (plane (highFace x z ρ)) port < 0 ∧
    signedSide (plane (lowFace x z ρ)) port < 0 ∧
    signedSide (plane (midFace x z ρ)) port < 0 ∧
    signedSide (plane (midFace x z ρ)) origin < 0 := by
  obtain ⟨a,b,k,_⟩ := Split.denominator h.lower h.upper
  have bp : 0 < beta x.1 z.1 := by grind only
  have u := Rat.mul_pos h.lower bp
  have s : 0 < tilt x.1 z.1 ρ := Rat.mul_pos h.raised (Rat.inv_pos.mpr u)
  have sx := Rat.mul_pos s x0
  have sz := Rat.mul_le_mul_of_nonneg_left z1 (Rat.le_of_lt s)
  have bound := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt s)
  have e : tilt x.1 z.1 ρ*((x.1-z.1)*beta x.1 z.1) = ρ :=
    Rat.div_mul_cancel (Rat.ne_of_gt u)
  have id : ρ/alpha x.1 z.1 = 4*tilt x.1 z.1 ρ*beta x.1 z.1 := by
    have eq := Rat.div_mul_cancel (a:=ρ) (Rat.ne_of_gt a)
    have d := h.lower
    unfold ExtraAngle.alpha at eq ⊢
    grind
  have y := Rat.mul_pos s bp
  obtain ⟨i,j,l⟩ := h.signed port
  have o := (h.signed origin).2.2
  simp only [leftValue,port,origin] at i j l o
  unfold port origin
  grind only

theorem Gap.column (h : Gap x z ρ) (y : Sample) :
    let s := tilt x.1 z.1 ρ
    let base := planeValue (edgeGradient x z) y
    signedSide (plane (highFace x z ρ)) (samplePoint y) = base + s*(y.1-x.1) ∧
    signedSide (plane (lowFace x z ρ)) (samplePoint y) = base - s*(y.1-z.1) ∧
    signedSide (plane (midFace x z ρ)) (samplePoint y) = base := by
  have t := h.signed (samplePoint y)
  simp only [leftValue,planeValue,samplePoint] at t ⊢
  grind only

end Bridge.Roof
