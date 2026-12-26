import Bridge.Roof

namespace Bridge.Roof
open SingleCut ConvexUnfolding ConvexUnfolding.SectionC
open ConvexUnfolding.SectionE RationalArea
open SourceComparisonBounds SourceComparisonPyramid SourceComparisonTransfer
open SourceReferenceGradients SourcePlacement DyadicBounds SourceRounding
open SourceCurvatureCycle SectionD.SourceFanReferenceSupport PointwiseStellarAlgebra
open Bridge.Chain Bridge.Chain.Patch Padded Lean.Grind
open ExtraAngle (alpha beta)
set_option maxHeartbeats 500000

theorem lifted {x z Y s : Rat} {p : Nat} (dist : x-z = radius p) (small : 1000 ≤ p)
    (weight : 0 < Y ∧ Y ≤ 1) (mult : 0 < s ∧ s ≤ 1) :
    0 ≤ s * Split.lift x z Y p ∧ s * Split.lift x z Y p ≤ radius 353 := by
  have pos := radius_pos p
  have tiny := radius_mono 1000 p small
  have b : radius 1000 ≤ 1/4 := by decide +kernel
  obtain ⟨a,bl,bh,_⟩ := Split.denominator (x:=x) (z:=z) (by grind only) (by grind only)
  have au : alpha x z ≤ 1 := by unfold alpha; grind only
  have bu : beta x z ≤ 1 := by grind only
  have bp : 0 < beta x z := by grind only
  have lim {r t : Rat} (r0 : 0 < r) (r1 : r ≤ radius p) (t0 : 0 < t) (t1 : t ≤ 1) :
      0 < r*t ∧ r*t ≤ radius p := by
    have h := Rat.mul_le_mul_of_nonneg_left t1 (Rat.le_of_lt r0)
    exact ⟨Rat.mul_pos r0 t0,by grind only⟩
  have h1 := lim (r:=x-z) (by grind only) (by grind only) a au
  have h2 := lim h1.1 h1.2 bp bu
  have h3 := lim h2.1 h2.2 bp bu
  have h4 : 0 < Split.denom x z * Y ∧ Split.denom x z * Y ≤ radius p :=
    lim h3.1 h3.2 weight.1 weight.2
  obtain ⟨l,u,_⟩ := floorSqrt_bounds _ (3*p) (Rat.le_of_lt h4.1)
  have h5 : radius 1000 < radius 353*radius 353 := by decide +kernel
  have h6 : Split.lift x z Y p ≤ radius 353 := by
    unfold Split.lift
    by_cases v : radius 353 < floorSqrt (Split.denom x z * Y) (3*p)
    · have a1 := Rat.mul_lt_mul_of_pos_left v (radius_pos 353)
      have a2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt v) l
      grind only
    · grind only
  have low : 0 ≤ Split.lift x z Y p := l
  have m := Rat.mul_le_mul_of_nonneg_right mult.2 low
  exact ⟨Rat.mul_nonneg (Rat.le_of_lt mult.1) low,by grind only⟩

def inside (f : Facet) : Prop :=
  signedSide f origin ≤ 0 ∧ signedSide f port ≤ 0 ∧ signedSide f thirdRoot ≤ 0 ∧
  signedSide f SourceComparisonPyramid.apex ≤ 0 ∧
  (signedSide f origin < 0 ∨ signedSide f port < 0 ∨ signedSide f thirdRoot < 0 ∨
    signedSide f SourceComparisonPyramid.apex < 0)

theorem sample {f : Facet} (h : inside f) (s : Sample)
    (y : centerY/2 < s.1) (yu : s.1 ≤ centerY) (pos : 0 < s.2)
    (z : s.2 < comparisonHeight/2) : signedSide f (samplePoint s) < 0 := by
  obtain ⟨hl,hr,ht,ha,strict⟩ := h
  have cp := fixed_center_bounds.1
  have hp : 0 < comparisonHeight := by decide +kernel
  have h1 := Rat.mul_lt_mul_of_pos_right z cp
  have h2 := Rat.mul_lt_mul_of_pos_right y hp
  obtain ⟨a,b,c,_⟩ := vertex_weights s (by grind only) yu pos (by grind only)
  have l := Rat.mul_nonneg (Rat.le_of_lt c) (show 0 ≤ -signedSide f origin by grind only)
  have r := Rat.mul_nonneg (Rat.le_of_lt c) (show 0 ≤ -signedSide f port by grind only)
  have t := Rat.mul_nonneg (Rat.le_of_lt b) (show 0 ≤ -signedSide f thirdRoot by grind only)
  have k := Rat.mul_nonneg (Rat.le_of_lt a)
    (show 0 ≤ -signedSide f SourceComparisonPyramid.apex by grind only)
  rw [signedSide_barycentric]
  rcases strict with l0|r0|t0|a0
  · have := Rat.mul_pos c (show 0 < -signedSide f origin by grind only); grind only
  · have := Rat.mul_pos c (show 0 < -signedSide f port by grind only); grind only
  · have := Rat.mul_pos b (show 0 < -signedSide f thirdRoot by grind only); grind only
  · have := Rat.mul_pos a (show 0 < -signedSide f SourceComparisonPyramid.apex by grind only)
    grind only

def reduced (x z : Sample) (u : Rat) : Sample :=
  ((x.1+z.1)/2,(x.2+z.2)/2+u/(2*beta x.1 z.1))

theorem reduce (f : Facet) (x z : Sample) (u : Rat) (b : 0 < beta x.1 z.1) :
    signedSide f (Faces.tip x z u) =
      alpha x.1 z.1 * signedSide f origin +
      2*beta x.1 z.1 * signedSide f (samplePoint (reduced x z u)) := by
  have eq := Rat.div_mul_cancel (a:=u) (show 2*beta x.1 z.1 ≠ 0 by grind only)
  have be : 2*beta x.1 z.1 = 1-alpha x.1 z.1 := by unfold beta; grind only
  simp only [signedSide,dot3,sub3,samplePoint,origin,Faces.tip,ExtraAngle.extra,
    ExtraAngle.add,ExtraAngle.scale,ExtraAngle.column,ExtraAngle.L,reduced]
  grind only

theorem tip {f : Facet} (h : inside f) {x z : Sample} {u : Rat} (hx : zone x)
    (hz : zone z) (gap : 0 < x.1-z.1) (small : x.1-z.1 ≤ 1/4)
    (height : 0 ≤ u ∧ u ≤ radius 353) : signedSide f (Faces.tip x z u) < 0 := by
  obtain ⟨al,bl,bh,_⟩ := Split.denominator gap small
  have bp : 0 < beta x.1 z.1 := by grind only
  have den : 0 < 2*beta x.1 z.1 := by grind only
  obtain ⟨xl,xu,xz,xt⟩ := hx
  obtain ⟨zl,zu,zz,zt⟩ := hz
  have dl := Rat.mul_nonneg height.1 (Rat.le_of_lt (Rat.inv_pos.mpr den))
  have lo : 0 ≤ u/(2*beta x.1 z.1) := dl
  have hi : u/(2*beta x.1 z.1) ≤ 2*radius 353 := by
    apply Rat.le_of_mul_le_mul_right _ den
    rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
    have t := Rat.mul_le_mul_of_nonneg_left bl (radius_nonneg 353)
    have pp := radius_pos 353
    grind only
  have top : 3*radius 353 < comparisonHeight/2 := by decide +kernel
  have strict := sample h (reduced x z u) (by simp only [reduced]; grind only)
    (by simp only [reduced]; grind only) (by simp only [reduced]; grind only)
    (by simp only [reduced]; grind only)
  rw [reduce f x z u bp]
  have s := Rat.mul_pos den (show 0 < -signedSide f (samplePoint (reduced x z u)) by grind only)
  have r := Rat.mul_nonneg (Rat.le_of_lt al) (show 0 ≤ -signedSide f origin by have := h.1; grind only)
  grind only

end Bridge.Roof
