import Bridge.CapSides

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

theorem extend_line {a b c w E o : Point Rat}
    (ha : side E o a < 0) (hb : side E o b < 0) (hw : 0 < side E o w)
    (abc : 0 < orient a b c) (baw : 0 < orient b a w)
    (bcw : 0 < orient b c w) (caw : 0 < orient c a w) : side E o c < 0 := by
  have identity : orient b a w * side E o c =
      orient b c w * side E o a + orient c a w * side E o b - orient a b c * side E o w := by
    simp only [orient,SectionI.PropW.side,det,sub]
    grind only
  have l := Rat.mul_pos bcw (show 0 < -side E o a by grind only)
  have r := Rat.mul_pos caw (show 0 < -side E o b by grind only)
  have t := Rat.mul_pos abc hw
  apply Classical.byContradiction
  intro non
  have := Rat.mul_nonneg (Rat.le_of_lt baw) (show 0 ≤ side E o c by grind only)
  grind only

private theorem shift (U V U' V' : Point Rat) {e : Rat}
    (u : n1 U ≤ 8) (v : n1 V ≤ 8)
    (dx : n1 (sub U' U) ≤ 2*e) (dy : n1 (sub V' V) ≤ 2*e)
    (small : e ≤ 1) : det U V - 36*e ≤ det U' V' := by
  have pos := n1_nonneg (sub U' U)
  have lim : n1 U' ≤ 10 := by
    have tmp := n1_add_le (sub U' U) U
    have eq : add (sub U' U) U = U' := by apply Prod.ext <;> simp only [add,sub] <;> grind only
    rw [eq] at tmp
    grind only
  have bound (x y : Point Rat) (m n : Rat) (a : n1 x ≤ m) (b : n1 y ≤ n) :
      -(m*n) ≤ det x y := by
    have := Rat.mul_le_mul_of_nonneg_right a (n1_nonneg y)
    have := Rat.mul_le_mul_of_nonneg_left b (Rat.le_trans (n1_nonneg x) a)
    have := det_abs_le x y
    have := neg_abs_le (det x y)
    grind only
  have a := bound (sub U' U) V _ _ dx v
  have b := bound U' (sub V' V) _ _ lim dy
  have eq : det U' V' = det U V + det (sub U' U) V + det U' (sub V' V) := by
    simp only [det,sub]
    grind only
  grind only

theorem actual_sign {a b c x y z : Point Rat}
    (m : n1 a ≤ 4) (n : n1 b ≤ 4) (l : n1 c ≤ 4)
    (u : n1 (sub x a) ≤ radius 1900) (v : n1 (sub y b) ≤ radius 1900)
    (w : n1 (sub z c) ≤ radius 1900)
    (pos : radius 1800 < orient a b c) : 0 < orient x y z := by
  have diff (b y : Point Rat) (h : n1 (sub y b) ≤ radius 1900) :
      n1 (sub (sub y x) (sub b a)) ≤ 2 * radius 1900 := by
    have eq : sub (sub y x) (sub b a) = sub (sub y b) (sub x a) := by
      apply Prod.ext <;> simp only [sub] <;> grind only
    rw [eq]
    have := n1_sub_le (sub y b) (sub x a)
    grind only
  have h := shift (sub b a) (sub c a) (sub y x) (sub z x)
    (Rat.le_trans (n1_sub_le _ _) (by grind only))
    (Rat.le_trans (n1_sub_le _ _) (by grind only))
    (diff _ _ v) (diff _ _ w) (radius_le_one _)
  change orient a b c - 36*radius 1900 ≤ orient x y z at h
  have : 36*radius 1900 ≤ radius 1800 := by decide +kernel
  grind only

end
end Bridge.Forward.Mixed
