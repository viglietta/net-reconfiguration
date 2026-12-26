import Bridge.GuardExpansion
import ConvexUnfolding.Nets.TheoremT.SignedRatio
import ConvexUnfolding.Nets.PropW.FaceTT

namespace Bridge.GuardRatio
open ConvexUnfolding TriangleSemantics PlaneRigidity RationalTreeDevelopment
open SectionI SectionI.PropW SectionI.TheoremT SectionJ.TheoremT
open Lean.Grind
set_option maxHeartbeats 900000

structure Gram (x y u v : Point Rat) (a b t : Rat) : Prop where
  first : sq x = sq u + t*(a*a)
  mixed : dot x y = dot u v + t*(a*b)
  second : sq y = sq v + t*(b*b)

theorem Gram.area {x y u v : Point Rat} {a b t : Rat} (h : Gram x y u v a b t) :
    (det x y).abs*(det x y).abs = det u v * det u v + t * crossQ u v a b := by
  have eq : crossQ u v a b = sq u*(b*b) + a*a*sq v - 2*dot u v*(a*b) := by
    unfold crossQ sq dot
    grind only
  have h1 := lagrange x y
  have h2 := lagrange u v
  rw [abs_sq,eq]
  rw [h.first,h.mixed,h.second] at h1
  grind only

theorem area_eq {x y u v : Point Rat} (s : sq x = sq u) (m : dot x y = dot u v)
    (r : sq y = sq v) : det x y * det x y = det u v * det u v := by
  have h := lagrange x y
  rw [s,m,r] at h
  have := lagrange u v
  grind only

theorem abs_eq {x y u v : Point Rat} (s : sq x = sq u) (m : dot x y = dot u v)
    (r : sq y = sq v) : (det x y).abs = (det u v).abs := by
  have h := area_eq s m r
  have hx := abs_nonneg' (det x y)
  have hu := abs_nonneg' (det u v)
  have sx := abs_sq (det x y)
  have su := abs_sq (det u v)
  have eq : ((det x y).abs-(det u v).abs)*((det x y).abs+(det u v).abs) = 0 := by grind only
  rcases Rat.mul_eq_zero.mp eq with ha|ha <;> grind only

private theorem final_neg (x y : Point Rat) (a b t D : Rat) :
    finalRatio x y a b t (-D) = conjP (finalRatio x y a b t D) := by
  apply Prod.ext
  · rfl
  · simp only [finalRatio,conjP,Rat.div_def]; grind only

theorem transfer (x y X Y u v U V : Point Rat) (a b α β t : Rat)
    (s : sq x = sq u) (m : dot x y = dot u v) (r : sq y = sq v)
    (phys : Gram X Y U V α β t)
    (sgn : 0 < det x y ↔ 0 < det X Y) :
    n1 (sub (sub (zOf X Y) (zOf x y)) (smul t (etaOf x y a b))) =
    n1 (sub (sub (finalRatio U V α β t (det X Y).abs)
      (footRatio u v (det x y).abs)) (smul t (firstRatio u v a b (det x y).abs))) := by
  have fe : zOf X Y = finalRatio U V α β t (det X Y) := by
    rw [zOf,phys.first,phys.mixed]; rfl
  have ze : zOf x y = footRatio u v (det x y) := by rw [zOf,s,m]; rfl
  have re : etaOf x y a b = firstRatio u v a b (det x y) := by
    have eq : crossQ u v a b = sq u*(b*b)+a*a*sq v - 2*dot u v*(a*b) := by
      unfold crossQ sq dot
      grind only
    rw [firstRatio,eq,etaOf,d1Of,s,r,m]
    rfl
  rw [fe,ze,re]
  by_cases h : 0 < det x y
  · rw [Rat.abs_of_nonneg (Rat.le_of_lt h),Rat.abs_of_nonneg (Rat.le_of_lt (sgn.mp h))]
  · have lo : det x y ≤ 0 := by grind only
    have hi : det X Y ≤ 0 := by grind only
    rw [abs_eq_neg_of_nonpos _ lo,abs_eq_neg_of_nonpos _ hi,final_neg,footRatio_neg,firstRatio_neg]
    exact (signMap_residual true _ _ _ t).symm

theorem error (x y X Y u v U V : Point Rat) (a b α β t e P S D : Rat)
    (s : sq x = sq u) (m : dot x y = dot u v) (r : sq y = sq v)
    (phys : Gram X Y U V α β t) (sgn : 0 < det x y ↔ 0 < det X Y)
    (hP : 1 ≤ P) (hu : n1 u ≤ P) (hv : n1 v ≤ P) (ha : a.abs ≤ P) (hb : b.abs ≤ P)
    (hS0 : 0 < S) (hS : S ≤ sq u) (hD0 : 0 < D) (hD : D ≤ (det u v).abs)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (htt : t*t ≤ e) (he : e ≤ 1)
    (hU : n1 (sub U u) ≤ e) (hV : n1 (sub V v) ≤ e)
    (hα : (α-a).abs ≤ e) (hβ : (β-b).abs ≤ e) (small : 12*P*e ≤ S) :
    n1 (sub (sub (zOf X Y) (zOf x y)) (smul t (etaOf x y a b))) ≤ g3Const P S D * e := by
  rw [transfer _ _ _ _ _ _ _ _ _ _ _ _ _ s m r phys sgn,abs_eq s m r]
  exact face_ratio_expansion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hu hv ha hb hS0 hS hD0 hD
    (abs_sq _) ht ht1 htt he hU hV hα hβ small (abs_nonneg' _) phys.area

end Bridge.GuardRatio
