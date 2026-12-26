module

public import ConvexUnfolding.Nets.TheoremT.Lower

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Signed ratios with absolute reference area
The absolute-area ratios and their conjugates satisfy the inherited first-order
equations and bounds for either nonzero determinant sign. No layout existence
or global geometric classification is asserted.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT

def signMap (flip : Bool) (z : Point Rat) : Point Rat := if flip then conjP z else z

theorem conjP_n1 (z : Point Rat) : n1 (conjP z) = n1 z := by
  unfold conjP n1
  rw [Rat.abs_neg]

theorem conjP_sq (z : Point Rat) : sq (conjP z) = sq z := by
  unfold conjP sq dot
  grind

theorem conjP_dot (u v : Point Rat) : dot (conjP u) (conjP v) = dot u v := by
  unfold conjP dot
  grind

theorem conjP_det (u v : Point Rat) : det (conjP u) (conjP v) = -det u v := by
  unfold conjP det
  grind

theorem signMap_n1 (flip : Bool) (z : Point Rat) : n1 (signMap flip z) = n1 z := by
  cases flip <;> simp only [signMap, Bool.false_eq_true, ↓reduceIte, conjP_n1]

theorem signMap_sub (flip : Bool) (z w : Point Rat) :
    signMap flip (sub z w) = sub (signMap flip z) (signMap flip w) := by
  cases flip <;> simp only [signMap, Bool.false_eq_true, ↓reduceIte]
  unfold conjP sub
  grind

theorem signMap_smul (flip : Bool) (t : Rat) (z : Point Rat) :
    signMap flip (smul t z) = smul t (signMap flip z) := by
  cases flip <;> simp only [signMap, Bool.false_eq_true, ↓reduceIte]
  unfold conjP smul
  apply Prod.ext <;> simp only <;> grind

theorem signMap_residual (flip : Bool) (z' z η : Point Rat) (t : Rat) :
    n1 (sub (sub (signMap flip z') (signMap flip z)) (smul t (signMap flip η))) =
      n1 (sub (sub z' z) (smul t η)) := by
  rw [← signMap_smul, ← signMap_sub, ← signMap_sub, signMap_n1]

theorem ratioEqs_signMap (flip : Bool) (z η h h' : Point Rat) (H0 H1 H2 : Rat)
    (hh : sq h' = sq h) (hR : RatioEqs z η h H0 H1 H2) :
    RatioEqs (signMap flip z) (signMap flip η) h' H0 H1 H2 := by
  cases flip
  · change RatioEqs z η h' H0 H1 H2
    unfold RatioEqs at *
    rw [hh]
    exact hR
  · exact ratioEqs_conj z η h h' H0 H1 H2 hh hR

theorem abs_eq_neg_of_nonpos (d : Rat) (hd : d ≤ 0) : d.abs = -d := by
  rw [← Rat.abs_neg, Rat.abs_of_nonneg (show 0 ≤ -d by grind)]

def absZ (u v : Point Rat) : Point Rat := footRatio u v (det u v).abs
def absEta (u v : Point Rat) (a b : Rat) : Point Rat := firstRatio u v a b (det u v).abs

theorem absZ_pos (u v : Point Rat) (hd : 0 ≤ det u v) : absZ u v = zOf u v := by
  unfold absZ
  rw [Rat.abs_of_nonneg hd]
  rfl

theorem absZ_neg (u v : Point Rat) (hd : det u v ≤ 0) : absZ u v = conjP (zOf u v) := by
  unfold absZ
  rw [abs_eq_neg_of_nonpos _ hd, footRatio_neg, footRatio_det]

theorem absEta_pos (u v : Point Rat) (a b : Rat) (hd : 0 ≤ det u v) :
    absEta u v a b = etaOf u v a b := by
  unfold absEta
  rw [Rat.abs_of_nonneg hd, firstRatio_eq_etaOf]

theorem absEta_neg (u v : Point Rat) (a b : Rat) (hd : det u v ≤ 0) :
    absEta u v a b = conjP (etaOf u v a b) := by
  unfold absEta
  rw [abs_eq_neg_of_nonpos _ hd, firstRatio_neg, firstRatio_eq_etaOf]

theorem etaOf_conj (u v : Point Rat) (a b : Rat) :
    etaOf (conjP u) (conjP v) a b = conjP (etaOf u v a b) := by
  unfold etaOf d1Of
  rw [conjP_sq, conjP_sq, conjP_dot, conjP_det]
  have hi : (2 * (-det u v))⁻¹ = -(2 * det u v)⁻¹ := by grind
  simp only [Rat.div_def]
  rw [hi]
  unfold conjP
  apply Prod.ext <;> simp only <;> grind

theorem absRatioEqs (u v h : Point Rat) (H0 a b : Rat)
    (hs : sq u ≠ 0) (hd : det u v ≠ 0) (hh : sq h = sq u) :
    RatioEqs (absZ u v) (absEta u v a b) h H0 (H0+a) (H0+b) := by
  have hr := etaOf_ratioEqs u v H0 a b hs hd
  by_cases hp : 0 ≤ det u v
  · rw [absZ_pos u v hp, absEta_pos u v a b hp]
    unfold RatioEqs at *
    rw [hh]
    exact hr
  · have hn : det u v ≤ 0 := by grind
    rw [absZ_neg u v hn, absEta_neg u v a b hn]
    exact ratioEqs_conj _ _ _ _ _ _ _ hh hr

theorem absZ_n1 (u v : Point Rat) : n1 (absZ u v) = n1 (zOf u v) := by
  by_cases hp : 0 ≤ det u v
  · rw [absZ_pos u v hp]
  · rw [absZ_neg u v (by grind), conjP_n1]

theorem absEta_n1 (u v : Point Rat) (a b : Rat) :
    n1 (absEta u v a b) = n1 (etaOf u v a b) := by
  by_cases hp : 0 ≤ det u v
  · rw [absEta_pos u v a b hp]
  · rw [absEta_neg u v a b (by grind), conjP_n1]

theorem absEta_bound (u v : Point Rat) (a b P Smin Dmin : Rat)
    (hu : n1 u ≤ P) (hv : n1 v ≤ P) (ha : a.abs ≤ P) (hb : b.abs ≤ P)
    (hS0 : 0 < Smin) (hS : Smin ≤ sq u) (hD0 : 0 < Dmin)
    (hD : Dmin ≤ (det u v).abs) :
    n1 (absEta u v a b) ≤ HetaC P Smin Dmin := by
  rw [absEta_n1]
  by_cases hp : 0 ≤ det u v
  · rw [Rat.abs_of_nonneg hp] at hD
    exact n1_etaOf_le u v a b P Smin Dmin hu hv ha hb hS0 hS hD0 hD
  · have hn : det u v ≤ 0 := by grind
    rw [abs_eq_neg_of_nonpos _ hn] at hD
    have hh := n1_etaOf_le (conjP u) (conjP v) a b P Smin Dmin
      (by rw [conjP_n1]; exact hu) (by rw [conjP_n1]; exact hv) ha hb hS0
      (by rw [conjP_sq]; exact hS) hD0 (by rw [conjP_det]; exact hD)
    rwa [etaOf_conj, conjP_n1] at hh

theorem signed_corner_bound (flip : Bool) (u v : Point Rat) (P Smin : Rat)
    (hu : n1 u ≤ P) (hv : n1 v ≤ P) (hS0 : 0 < Smin) (hS : Smin ≤ sq u) (k : Fin 3) :
    n1 (cornerZ (signMap flip (absZ u v)) k) ≤ ZcC P Smin := by
  have hz := n1_zOf_le u v P Smin hu hv hS0 hS
  have hc := n1_cornerZ_le (signMap flip (absZ u v)) k
  rw [signMap_n1, absZ_n1] at hc
  unfold ZcC
  grind

#print axioms absRatioEqs
#print axioms absEta_bound
#print axioms signed_corner_bound

end ConvexUnfolding.SectionJ.TheoremT

