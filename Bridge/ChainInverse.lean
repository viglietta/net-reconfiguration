import Bridge.ChainPlacement
import ConvexUnfolding.Nets.Unfoldings.OrientedPullback
import ConvexUnfolding.Nets.TheoremT.Corners

namespace Bridge.Chain.Cuts
open ConvexUnfolding TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding AffineNormalization
open RationalDevelopmentCertificate ConnectedDevelopment
open SectionI SectionI.TheoremT SectionI.PropW
open SectionJ.Development
noncomputable section
set_option maxHeartbeats 500000

private theorem pull_scale (s t : Triangle Rat) (c : Rat) (x : Point Rat) :
    pullVector s t (smul c x) = smul c (pullVector s t x) := by
  unfold pullVector smul dot
  apply Prod.ext <;> simp only <;> grind

private theorem pull_bound (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (x : Point Rat) : n1 (pullVector s t x) ≤ 2*n1 x := by
  have a := n1_sq_le (pullVector s t x)
  have b : sq (pullVector s t x) = sq x := pullVector_dot s t hd hg x x
  have c := sq_le_n1 x
  have d := Rat.mul_nonneg (n1_nonneg x) (n1_nonneg x)
  apply Classical.byContradiction
  intro bad
  have h : 0 < n1 (pullVector s t x) - 2*n1 x := by grind only
  have lo := n1_nonneg x
  have k : 0 < n1 (pullVector s t x) + 2*n1 x := by grind only
  have := Rat.mul_pos h k
  grind only

def shifted (B : Rat) := 1+4*B

theorem inverse_bounds {F : Nat} {X Lay : Nat → Triangle Rat} {U : Nat → Fin 3 → Point Rat}
    {c B : Rat} (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (small : n1 s.a ≤ 1) (fixed : n1 t.a ≤ B)
    (est : CornerBounds.Bounds F X Lay U c (c*c*B) B B) :
    CornerBounds.Bounds F (inverseLayout s t X) (inverseLayout s t Lay) (pulledField s t U)
      c (c*c*shifted B) (shifted B) (shifted B) := by
  have pos := est.rad
  have sq := Rat.mul_nonneg (Rat.le_of_lt est.pos) (Rat.le_of_lt est.pos)
  have big : 0 ≤ shifted B := by unfold shifted; grind only
  refine ⟨est.pos,Rat.mul_nonneg sq big,big,big,?_,?_,?_⟩
  · intro i hi k
    simp only [inverseLayout,corner_map,inversePoint_difference,pulledField,← pull_scale,
      ← pullVector_sub]
    apply Rat.le_trans (pull_bound s t hd hg _)
    have m := est.near i hi k
    have p := Rat.mul_nonneg sq pos
    unfold shifted
    grind only
  · intro i hi k
    simp only [inverseLayout,corner_map,inversePoint]
    apply Rat.le_trans (n1_add_le _ _)
    have a := pull_bound s t hd hg (sub (corner (Lay i) k) t.a)
    have b := n1_sub_le (corner (Lay i) k) t.a
    have d := est.here i hi k
    unfold shifted
    grind only
  · intro i hi k
    apply Rat.le_trans (pull_bound s t hd hg _)
    have upper := est.speed i hi k
    unfold shifted
    grind only

end
end Bridge.Chain.Cuts
