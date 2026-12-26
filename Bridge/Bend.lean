import Bridge.TipBudget

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}
open SourcePlacement SourceReferencePlanes SourceChainSupport SourceSlopeOrder
open SourceReferenceCurvature

private theorem width_bound {g : Rat × Rat} {x : Sample} {r c H : Rat}
    (hz : c/2 < x.1 ∧ x.1 ≤ c ∧ 0 < x.2 ∧ x.2 ≤ H)
    (l : 0 < c) (h : 2*c ≤ r)
    (onLine : planeValue g x = 0) (root : planeValue g (r,0) ≤ 0)
    (port : g.1 ≤ 0) : -g.1 ≤ 4*H := by
  obtain ⟨lo,hi,_,top⟩ := hz
  have pos : 0 < r := by grind only
  simp only [planeValue] at onLine root
  have a := Rat.mul_le_mul_of_nonneg_left root (show 0 ≤ x.1 by grind only)
  have b := Rat.mul_le_mul_of_nonneg_right (show 0 ≤ r-2*x.1 by grind only)
    (show 0 ≤ -g.1 by grind only)
  have c : r * (g.1/2+g.2*x.1+x.2) = 0 := by rw [onLine]; grind only
  have e := Rat.mul_le_mul_of_nonneg_left top (Rat.le_of_lt pos)
  apply Rat.le_of_mul_le_mul_right _ pos
  grind only

theorem line_bounds {a b x : Sample} (gap : b.1 < a.1) (h : straight d p q
    (samplePoint a,origin,samplePoint b)) (hz : zone x)
    (eq : planeValue (edgeGradient a b) x = 0) :
    (edgeGradient a b).1 ≤ 0 ∧ -(edgeGradient a b).1 ≤ 4*radius 353 := by
  rw [straight,plane_left a b (Rat.ne_of_gt gap)] at h
  have top := (h (samplePoint (rootY,0)) (by simp [bare,line])).1
  have right := (h port (by simp [bare])).1
  have ta := (edgeGradient_incidence a b (Rat.ne_of_gt gap)).1
  rw [left_side a b _ ta] at top right
  simp only [leftValue,port,samplePoint] at right top
  have r : (edgeGradient a b).1 ≤ 0 := by grind only
  exact ⟨r,width_bound (c:=centerY) (r:=rootY) hz (by decide +kernel) (by decide +kernel) eq (by simp only [planeValue]; grind only) r⟩

private theorem gap_of_product {u v s K F : Rat} (pos : 0 < s)
    (margin : 8*radius 353*s < F) (big : F ≤ K) (bound : v ≤ 8*radius 353)
    (vn : 0 ≤ v) (mul : K = u*v) : s < u := by
  apply Classical.byContradiction
  intro bad
  have h := Rat.mul_le_mul_of_nonneg_right (show u ≤ s by grind only) vn
  have g := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt pos)
  grind only

theorem bend (two : 2 ≤ d.labels.length) {a x z : Sample} {cs : List Sample}
    {s : Rat} (pos : 0 < s) (sq : s*s ≤ unit d)
    (ord : YOrder a (x::z::cs)) (hz : zone x)
    (prev : straight d p q (samplePoint a,origin,samplePoint x))
    (next : straight d p q (samplePoint x,origin,samplePoint z))
    (mass : (B d:Rat)*unit d/16 ≤ curvatureAt a x (z::cs)) :
    s < (edgeGradient a x).2 - (edgeGradient x z).2 ∧ 4*s < -(edgeGradient a x).1 := by
  have i := (edgeGradient_incidence a x (Rat.ne_of_gt ord.1)).2
  have j := (edgeGradient_incidence x z (Rat.ne_of_gt ord.2.1)).1
  obtain ⟨ga,ma⟩ := line_bounds d ord.1 prev hz i
  obtain ⟨gx,mx⟩ := line_bounds d ord.2.1 next hz j
  have h := curvatureAt_firstGradient a x (z::cs) ord
  let K := curvatureAt a x (z::cs)
  let g := edgeGradient a x
  let u := edgeGradient x z
  have yp := yorder_positive x (z::cs) ord.2
  have ht : 0 < 2*x.1 := by grind only
  have eq : K*(2*x.1) = g.1*g.1-u.1*u.1 := by
    unfold K
    rw [h]
    exact Rat.div_mul_cancel (Rat.ne_of_gt ht)
  have prod : K = (g.2-u.2)*(-g.1-u.1) := by
    change g.1/2 + g.2*x.1+x.2 = 0 at i
    change u.1/2 + u.2*x.1+x.2 = 0 at j
    have sub : 2*x.1*(g.2-u.2) = u.1-g.1 := by grind only
    have key : K*(2*x.1) = (g.2-u.2)*(-g.1-u.1)*(2*x.1) := by
      rw [eq,show (g.2-u.2)*(-g.1-u.1)*(2*x.1) = 2*x.1*(g.2-u.2)*(-g.1-u.1) by grind only,sub]
      grind only
    grind
  refine ⟨gap_of_product pos (tilt_margin d two pos sq) mass (by grind only)
    (by grind only) prod,?_⟩
  have m := intercept_margin d sq hz.1
  have large := Rat.mul_le_mul_of_nonneg_left mass (Rat.le_of_lt ht)
  have nn := Rat.mul_nonneg (show 0 ≤ -u.1 by grind only) (show 0 ≤ -u.1 by grind only)
  apply Classical.byContradiction
  intro bad
  have t : -g.1 ≤ 4*s := by grind only
  have a1 := Rat.mul_le_mul_of_nonneg_right t (show 0 ≤ -g.1 by grind only)
  have a2 := Rat.mul_le_mul_of_nonneg_left t (show 0 ≤ 4*s by grind only)
  grind only

end
end Bridge.Roof
