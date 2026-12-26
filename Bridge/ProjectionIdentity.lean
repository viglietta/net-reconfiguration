import Bridge.StableJoint

namespace Bridge.Correct
open ConvexUnfolding RationalArea SpatialDevelopmentCertificate
open BinaryTarget SectionI Val SectionC DyadicBounds CircuitBounds
open SingleCut Padded Chain Chain.Patch Lean.Grind GuardErrors
open SourceReferenceGradients SourceCurvatureCycle
set_option maxHeartbeats 650000
noncomputable section

private theorem minusZero (x : Rat) : x - 0 = x := by grind only

def target (b c w : Q3) (r : Rat) := BitSize.fromPoint ⟨origin,b,c⟩ r w

def shadow (b c w : Q3) (i : Fin 3) :=
  let q := Apex.cyclic ⟨origin,b,c⟩ i
  cross3 (sub3 q.a w) (sub3 q.b w)

theorem target_weight (b c w : Q3) (r : Rat) (i : Fin 3) :
    (target b c w r).weight i =
      dot3 (shadow b c w i) (rationalNormal b c r) / r := by
  simp [target,BitSize.fromPoint,sideU,sideV,origin,sub3,minusZero,shadow]

theorem target_height (b c w : Q3) (r : Rat) :
    (target b c w r).height = dot3 w (rationalNormal b c r) := by
  simp [target,BitSize.fromPoint,sideU,sideV,origin,sub3,minusZero]

theorem target_normal (b c w : Q3) (r : Rat) :
    (target b c w r).normal = rationalNormal b c r := by
  simp [target,BitSize.fromPoint,Apex.Input.normal,sideU,sideV,origin,sub3,minusZero,rationalNormal]

variable {b c w : Q3} {r : Rat}

theorem parent_norm (cert : AreaCertificate ⟨origin,b,c⟩ r) :
    r*r = sq3 (cross3 b c) := by
  simpa [sideU,sideV,origin,sub3,minusZero] using cert.2

private theorem product (nz : r ≠ 0) (b c d : Q3) :
    dot3 d (rationalNormal b c r) * r = dot3 d (cross3 b c) := by
  have eq : (1/r)*r = 1 := Rat.div_mul_cancel nz
  simp only [rationalNormal,dot3,scale3]
  grind only

private theorem cancelR (nz : r ≠ 0) {a b : Rat} (eq : a*r = b*r) : a = b := by
  have e := congrArg (fun x => x/r) eq
  simpa only [Rat.mul_div_cancel nz] using e

theorem target_sum (cert : AreaCertificate ⟨origin,b,c⟩ r) (w : Q3) :
    let D := target b c w r
    D.weight 0 + D.weight 1 + D.weight 2 = 1 := by
  intro D
  have value (i : Fin 3) : D.weight i * r * r = dot3 (shadow b c w i) (cross3 b c) := by
    rw [show D = _ from rfl,target_weight,Rat.div_mul_cancel cert.1,product cert.1]
  have eq : ∀ n, dot3 (shadow b c w 0) n + dot3 (shadow b c w 1) n +
      dot3 (shadow b c w 2) n = dot3 (cross3 b c) n := by
    intro n
    simp only [shadow,Apex.cyclic,origin,cross3,sub3,dot3]
    grind only
  apply cancelR cert.1
  apply cancelR cert.1
  rw [Rat.add_mul,Rat.add_mul,Rat.add_mul,Rat.add_mul,value,value,value,eq,Rat.one_mul]
  exact (parent_norm cert).symm

theorem target_recover (cert : AreaCertificate ⟨origin,b,c⟩ r) (w : Q3) :
    let D := target b c w r
    Apex.mix D.parent (D.weight 0) (D.weight 1) (D.weight 2) D.height D.normal = w := by
  intro D
  have v (i : Fin 3) : D.weight i * r * r = dot3 (shadow b c w i) (cross3 b c) := by
    unfold D
    rw [target_weight,Rat.div_mul_cancel cert.1,product cert.1]
  have ht : D.height * r = dot3 w (cross3 b c) := by
    unfold D
    rw [target_height,product cert.1]
  have norm := parent_norm cert
  have eq : (1/r)*r = 1 := Rat.div_mul_cancel cert.1
  have p : D.parent = ⟨origin,b,c⟩ := rfl
  have n : D.normal = scale3 (1/r) (cross3 b c) := target_normal b c w r
  have v1 := v 1
  have v2 := v 2
  simp only [Apex.mix,p,n,origin,scale3]
  have lift (j : Q3 → Rat)
      (ident : dot3 (shadow b c w 1) (cross3 b c) * j b +
        dot3 (shadow b c w 2) (cross3 b c) * j c +
        dot3 w (cross3 b c) * j (cross3 b c) = j w * sq3 (cross3 b c)) :
      D.weight 0 * 0 + D.weight 1 * j b + D.weight 2 * j c +
        D.height * (1/r * j (cross3 b c)) = j w := by
    apply cancelR cert.1
    apply cancelR cert.1
    rw [← v1,← v2,← ht,← norm] at ident
    grind only
  have x := lift Q3.x (by simp only [shadow,Apex.cyclic,origin,cross3,sub3,dot3,sq3]; grind only)
  have y := lift Q3.y (by simp only [shadow,Apex.cyclic,origin,cross3,sub3,dot3,sq3]; grind only)
  have z := lift Q3.z (by simp only [shadow,Apex.cyclic,origin,cross3,sub3,dot3,sq3]; grind only)
  rw [x,y,z]
end
end Bridge.Correct
