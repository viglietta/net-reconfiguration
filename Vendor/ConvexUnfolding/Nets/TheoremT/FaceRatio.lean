module

public import ConvexUnfolding.Nets.TheoremT.Strain

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: the first-order shape ratio of a face from its first-order Gram data (algebraic part of G3)

Module `ConvexUnfolding.Nets.TheoremT.FaceRatio`, namespace `ConvexUnfolding.SectionI.TheoremT`.

A layout face with hinge `u = b − a` and second edge `v = c − a` has ratio `zOf u v = (u·v, det(u,v))/|u|²`
(`zOf_ratio`). On the surface with heights `√t·H` its squared hinge length, Gram number and squared second edge
are `|u|² + t e²`, `u·v + t e f`, `|v|² + t f²` (`e = H₁ − H₀`, `f = H₂ − H₀`), and its doubled area squared is
`|u|²|v|² − (u·v)² + t (|u|² f² + e² |v|² − 2 (u·v) e f) + O(t²)`. The first-order term of the ratio
`(g' + i δ')/s'` is therefore `etaOf u v e f` below (with `δ' ≈ d + t·d₁`, `d₁ = (first-order of δ'²)/(2d)`).

Proved:

* `zOf_ratio`: `HasRatio ⟨a, b, c⟩ (zOf (b − a) (c − a))` whenever `|b − a|² ≠ 0`;
* **`etaOf_ratioEqs`**: `etaOf u v e f` satisfies the first-order ratio equations `RatioEqs` of `ConvexUnfolding.Nets.TheoremT.Strain`
  for the heights `H₀, H₀ + e, H₀ + f` (for `|u|² ≠ 0`, `det(u,v) ≠ 0`).

So the hypothesis `hR` of `TheoremT.theoremT_FHT` holds for `η := etaOf`. -/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI.PropW

/-- Shape ratio from the two edge vectors. -/
def zOf (u v : Point Rat) : Point Rat := (dot u v/sq u, det u v/sq u)

/-- First-order change of the doubled area. -/
def d1Of (u v : Point Rat) (e f : Rat) : Rat :=
  (sq u*(f*f)+(e*e)*sq v-2*dot u v*(e*f))/(2*det u v)

/-- First-order change of the shape ratio. -/
def etaOf (u v : Point Rat) (e f : Rat) : Point Rat :=
  (((e*f)*sq u-dot u v*(e*e))/(sq u*sq u), (d1Of u v e f*sq u-det u v*(e*e))/(sq u*sq u))

theorem zOf_ratio (a b c : Point Rat) (h : sq (sub b a)≠0) :
    HasRatio ⟨a, b, c⟩ (zOf (sub b a) (sub c a)) := by
  have hinv := Rat.mul_inv_cancel _ h
  unfold HasRatio zOf
  simp only [Rat.div_def]
  generalize hS : (sq (sub b a))⁻¹=is at hinv
  simp only [sq, dot, det, sub, add, cmul, hinge] at hinv ⊢
  apply Prod.ext <;> simp only [] <;> grind

/-- **`etaOf` solves the first-order ratio equations.** -/
theorem etaOf_ratioEqs (u v : Point Rat) (H0 e f : Rat) (hs : sq u≠0) (hd : det u v≠0) :
    RatioEqs (zOf u v) (etaOf u v e f) u H0 (H0+e) (H0+f) := by
  have his := Rat.mul_inv_cancel _ hs
  have hid := Rat.mul_inv_cancel _ hd
  have hl := lagrange u v
  unfold RatioEqs zOf etaOf d1Of
  simp only [Rat.div_def, Rat.inv_mul_rev]
  generalize (sq u)⁻¹=is at *
  generalize (det u v)⁻¹=id at *
  generalize hS : sq u=S at *
  generalize hG : dot u v=G at *
  generalize hD : det u v=D at *
  generalize hQ : sq v=Q at *
  have e2 : (2:Rat)⁻¹*2=1 := Rat.inv_mul_cancel 2 (by decide)
  generalize (2:Rat)⁻¹=i2 at *
  constructor
  · simp only [sq, dot]
    grind
  · simp only [sq, dot, sub, one]
    grind

end ConvexUnfolding.SectionI.TheoremT
