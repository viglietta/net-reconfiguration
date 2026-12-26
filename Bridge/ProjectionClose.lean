import Bridge.ProjectionScale

namespace Bridge.Correct
open ConvexUnfolding RationalArea SpatialDevelopmentCertificate
open BinaryTarget SectionI Val SectionC DyadicBounds CircuitBounds
open SingleCut Padded Chain Chain.Patch Lean.Grind GuardErrors
open SourceReferenceGradients SourceCurvatureCycle
set_option maxHeartbeats 650000
noncomputable section
namespace Margins
variable {b c w : Q3} {r : Rat} {p k A : Nat}
  (m : Margins b c w r (Con.squeezeOf k) (radius p))
include m

private theorem component (L : Rat) (j : Q3 → Rat) (lo : 0 ≤ L)
    (hb : Bounded (j b) L) (hc : Bounded (j c) L) (hn : Bounded (j (rationalNormal b c r)) 1) :
    let D := target b c w r
    Bounded ((D.weight' 0 - D.weight 0)*0 + (D.weight' 1 - D.weight 1)*j b +
      (D.weight' 2 - D.weight 2)*j c + (D.height' - D.height)*j D.normal)
      (deviation (8*p+48) k * (L+D.height*1)) := by
  let v (i : Fin 3) := if i=0 then (0:Rat) else if i=1 then j b else j c
  have e (i : Fin 3) : Bounded (v i) L := by
    unfold v
    split
    · exact bounded_zero _ lo
    · split
      · exact hb
      · exact hc
  exact m.ready.coordinate_error (Rat.le_of_lt (dev_pos _ _)) m.ratio_precision
    v _ L 1 e (by rw [target_normal]; exact hn)

theorem close (a : 8*p+80 ≤ A) :
    VBounded (sub3 (Concrete.unscale k (target b c w r).tip) (Concrete.unscale k w))
      (deviation A k) := by
  have hn := normal_bound m.cert
  have high := m.height.2
  have small := m.small
  have reserve := reserve_apex a k
  have dp := Rat.le_of_lt (dev_pos (8*p+48) k)
  have parent : (target b c w r).parent = ⟨origin,b,c⟩ := rfl
  refine ⟨?_,?_,?_⟩
  · have h := m.component 2 Q3.x
      (by decide) m.first.x m.second.x hn.1
    simp only [Bounded] at h
    have recov := congrArg Q3.x (target_recover m.cert w)
    have cap := Rat.mul_le_mul_of_nonneg_left (show 2 +
        (target b c w r).height * 1 ≤ 6 by grind only) dp
    simp only [Apex.mix,parent,origin] at recov
    change Bounded ((target b c w r).tip.x - w.x) (deviation A k)
    simp only [Apex.Input.tip,Apex.mix,parent,origin,Bounded]
    grind only
  · have h := m.component 2 Q3.y
      (by decide) m.first.y m.second.y hn.2.1
    simp only [Bounded] at h
    have recov := congrArg Q3.y (target_recover m.cert w)
    have cap := Rat.mul_le_mul_of_nonneg_left (show 2 +
        (target b c w r).height * 1 ≤ 6 by grind only) dp
    simp only [Apex.mix,parent,origin] at recov
    change Bounded ((target b c w r).tip.y - w.y) (deviation A k)
    simp only [Apex.Input.tip,Apex.mix,parent,origin,Bounded]
    grind only
  · have h := m.component (2*Con.squeezeOf k) Q3.z
      (by have := m.scale; grind only) m.first.z m.second.z hn.2.2
    simp only [Bounded] at h
    have recov := congrArg Q3.z (target_recover m.cert w)
    have cap := Rat.mul_le_mul_of_nonneg_left (show 2*Con.squeezeOf k +
        (target b c w r).height * 1 ≤ 6*Con.squeezeOf k by grind only) dp
    have lim := Rat.mul_le_mul_of_nonneg_right reserve (Rat.le_of_lt m.scale)
    simp only [Apex.mix,parent,origin] at recov
    change Bounded ((target b c w r).tip.z / Con.squeezeOf k - w.z / Con.squeezeOf k) (deviation A k)
    have div (u : Rat) : u / Con.squeezeOf k * Con.squeezeOf k = u :=
      Rat.div_mul_cancel (Rat.ne_of_gt m.scale)
    have a1 := div (target b c w r).tip.z
    have a2 := div w.z
    simp only [Apex.Input.tip,Apex.mix,parent,origin] at a1 ⊢
    constructor <;> apply Rat.le_of_mul_le_mul_right _ m.scale <;> grind only
end Margins
end
end Bridge.Correct
