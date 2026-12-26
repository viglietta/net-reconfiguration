import Bridge.OutsideSupport

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceComparisonBounds SourceComparisonPyramid SourceComparisonTransfer
open SourceReferenceGradients SourcePlacement SourceReferencePlanes
open SourceCurvatureCycle SourceFanReferenceSupport PointwiseStellarAlgebra
open SingleCut Chain Chain.Patch Padded Lean.Grind
open SectionI.FixedSupportCompletion LiteralStellarBirth
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

theorem reciprocal_identity (f : Facet) (x : Q3) :
    2*rootY*comparisonHeight*signedSide f x =
      -(rootY-centerY)*rightValue sideGradient x*signedSide f origin -
      (rootY-centerY)*leftValue sideGradient x*signedSide f port -
      2*centerY*leftValue baseGradient x*signedSide f thirdRoot +
      2*rootY*x.z*signedSide f SourceComparisonPyramid.apex := by
  have hc : centerY ≠ 0 := Rat.ne_of_gt fixed_center_bounds.1
  have hd : rootY-centerY ≠ 0 := by have := fixed_center_bounds.2; grind only
  simp only [leftValue,rightValue,sideGradient,baseGradient,signedSide,dot3,sub3,
    origin,port,thirdRoot,samplePoint,SourceComparisonPyramid.apex]
  grind

theorem horizontal (f : Facet) :
    2*rootY*(signedSide f SourceComparisonPyramid.apex - comparisonHeight*f.normal.z) =
      (rootY-centerY)*(signedSide f origin + signedSide f port) +
      2*centerY*signedSide f thirdRoot := by
  simp only [signedSide,dot3,sub3,origin,port,thirdRoot,samplePoint,SourceComparisonPyramid.apex]
  grind only

private theorem combine {a g b c u v l r t z y h x : Rat}
    (ha : 0 < a) (hg : 0 < g) (hb : 0 < b) (hc : 0 < c)
    (hu : u ≤ 0) (hv : v ≤ 0) (hl : l ≤ 0) (hr : r ≤ 0) (ht : t ≤ 0)
    (hz : z < 0) (yp : 0 < y) (hh : h ≤ 0)
    (e : a*x = -g*u*l - g*v*r - b*h*t + c*z*y) : x < 0 := by
  have term {k m n : Rat} (pos : 0 < k) (hm : m ≤ 0) (hn : n ≤ 0) : 0 ≤ k*m*n := by
    have q := Rat.mul_nonneg (Rat.le_of_lt pos) (show 0 ≤ -m by grind only)
    have w := Rat.mul_nonneg q (show 0 ≤ -n by grind only)
    grind only
  have e0 := term hg hu hl
  have e1 := term hg hv hr
  have e2 := term hb hh ht
  have e3 := Rat.mul_pos (Rat.mul_pos hc (show 0 < -z by grind only)) yp
  apply Classical.byContradiction
  intro contra
  have s := Rat.mul_nonneg (Rat.le_of_lt ha) (show 0 ≤ x by grind only)
  grind only

theorem lower {f : Facet} (l : signedSide f origin ≤ 0) (r : signedSide f port ≤ 0)
    (c : signedSide f thirdRoot ≤ 0) (up : 0 < signedSide f SourceComparisonPyramid.apex)
    {x : Q3} (reg : ComparisonRegion x) (down : x.z < 0) : signedSide f x < 0 := by
  have y : 0 < rootY := by decide +kernel
  have h : 0 < comparisonHeight := by decide +kernel
  have two : 0 < 2*rootY := Rat.mul_pos (by decide) y
  have gap : 0 < rootY-centerY := by have := fixed_center_bounds.2; grind only
  have cy : 0 < 2*centerY := Rat.mul_pos (by decide) fixed_center_bounds.1
  obtain ⟨_,a,b,d⟩ := reg
  exact combine (Rat.mul_pos two h) gap cy two b a l r c down up d (reciprocal_identity f x)

private theorem cancel {r y t x : Rat} (rp : 0 < r) (tp : 0 < t)
    (e : 2*r*(x-t) = (r-y)*(0+0)+2*y*0) : 0 < x := by
  apply Classical.byContradiction
  intro neg
  have m := Rat.mul_pos (show 0 < 2*r by grind only) (show 0 < t-x by grind only)
  grind only

noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

theorem above (h : Precision d p q L) {f : Facet} (normal : 0 < f.normal.z)
    (l : signedSide f origin ≤ 0) (r : signedSide f port ≤ 0) (c : signedSide f thirdRoot ≤ 0)
    {v : Point d} (mem : v ∈ Sequence.order d) (hit : signedSide f (point d p q v) = 0) :
    0 < signedSide f SourceComparisonPyramid.apex := by
  by_cases pos : 0 < signedSide f SourceComparisonPyramid.apex
  · exact pos
  have zero : signedSide f origin = 0 ∧ signedSide f port = 0 ∧ signedSide f thirdRoot = 0 := by
    apply Classical.byContradiction
    intro ne
    have s : inside f := ⟨l,r,c,by grind only,by grind only⟩
    exact (Rat.ne_of_lt (strict d h s v mem) hit).elim
  have y : 0 < rootY := by decide +kernel
  have top := Rat.mul_pos (show 0 < comparisonHeight by decide +kernel) normal
  have eq := horizontal f
  rw [zero.1,zero.2.1,zero.2.2] at eq
  exact cancel y top eq

theorem extend (h : Precision d p q L) {out : List EFacet} (support : FixedSupports out)
    {f : Facet} (normal : 0 < f.normal.z)
    (roots : VertexSupport f [origin,port,thirdRoot])
    {v : Point d} (mem : v ∈ Sequence.order d) (hit : signedSide f (point d p q v) = 0)
    (face : signedSide f f.p0 = 0 ∧ signedSide f f.p1 = 0 ∧ signedSide f f.p2 = 0) :
    VertexSupport f (fixedPoints out) := by
  have l := (roots origin (by simp)).1
  have r := (roots port (by simp)).1
  have c := (roots thirdRoot (by simp)).1
  have up := above d h normal l r c mem hit
  intro x hx
  by_cases m : x ∈ [origin,port,thirdRoot]
  · exact roots x m
  obtain ⟨_,_,_,_,_,_,_,ext,_⟩ := support
  obtain ⟨region,_,neg,_⟩ := ext x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have t := lower l r c up region (neg (by grind only) (by grind only) (by grind only))
  exact ⟨Rat.le_of_lt t,by grind only⟩
end
end Bridge.Roof
