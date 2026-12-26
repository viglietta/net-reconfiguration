module

public import ConvexUnfolding.Nets.TheoremT.Body6
public import ConvexUnfolding.Nets.TheoremT.Mirror

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Negatively oriented ("lower") facets: the per-face expansion with conjugated ratios

Module `ConvexUnfolding.Nets.TheoremT.Lower`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**Why.** The hypothesis `hpos` of `corT_con_body2 … 6` (every tree face has `det(u, v) > 0` at `t = 0` in its
stored corner order) cannot hold for a spanning tree of CON's mesh: by exact evaluation,
1236 of the 1798 `labels14` triples have negative footprint determinant in the
vtab footprint, and the fixed facets of `o.facets` are cyclic rotations of them (VAL's `FixCell`).
These are the lower faces of the nearly flat body; in a development they appear reflected, so their
layout ratio (in stored order) is the **conjugate** footprint ratio. This module provides the algebra
for the repair:

* `footRatio_neg`, `firstRatio_neg`: `footRatio u v (−D) = conj (footRatio u v D)`, same for `firstRatio`;
* **`final_face_expansion_lower`**: W3's G3 for a facet with `det(u, v) ≤ −Dmin < 0`:
  `n1 (finalRatio … − conj (zOf u v) − t·conj (etaOf u v a b)) ≤ g3Const P Smin Dmin·(4·2^A t² + t²)`
  (W3's `final_face_expansion` at `D = −det u v`; no new analysis);
* `ratioEqs_conj`: `RatioEqs` is invariant under conjugating `z, η` and replacing the hinge by any `h'` with
  `sq h' = sq h`;
* `n1_le_16_of_sq`: a hinge with `sq h = sq u`, `n1 u ≤ 8` has `n1 h ≤ 16` (so `Hh = 16` survives rotation).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionI.PropW

theorem footRatio_neg (u v : Point Rat) (D : Rat) : footRatio u v (-D)=conjP (footRatio u v D) := by
  unfold footRatio conjP
  apply Prod.ext
  · rfl
  · show _=_
    simp only [Rat.div_def]; grind

theorem firstRatio_neg (u v : Point Rat) (a b D : Rat) :
    firstRatio u v a b (-D)=conjP (firstRatio u v a b D) := by
  unfold firstRatio conjP
  apply Prod.ext
  · rfl
  · show _=_
    have hi : (2*(-D))⁻¹=-(2*D)⁻¹ := by grind
    simp only [Rat.div_def]
    rw [hi]; grind

theorem footRatio_det (u v : Point Rat) : footRatio u v (det u v)=zOf u v := rfl

/-- **W3's G3 for a negatively oriented facet** (conjugated reference ratio and first-order term). -/
theorem final_face_expansion_lower (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (f : LiteralStellarBirth.EFacet) (hf : f∈o.facets) (P Smin Dmin : Rat)
    (hP : 1≤P) (hu : n1 (faceU (f.value 0))≤P) (hv : n1 (faceV (f.value 0))≤P)
    (ha : (faceA (f.value 0)).abs≤P) (hb : (faceB (f.value 0)).abs≤P)
    (hS0 : 0<Smin) (hS : Smin≤sq (faceU (f.value 0))) (hD0 : 0<Dmin)
    (hD : Dmin≤-det (faceU (f.value 0)) (faceV (f.value 0)))
    (he1 : 4*(power o.certificate.error*(Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k)*
        (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k))+
        (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k)*
        (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k)≤1)
    (hsmall : 12*P*(4*(power o.certificate.error*(Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k)*
        (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k))+
        (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k)*
        (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k))≤Smin) :
    let t := Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k
    let F := f.value t
    let δ := 2*PointwiseEvaluation.value t (LiteralBodyCertificate.physicalArea f)
    n1 (sub (sub (finalRatio (faceU F) (faceV F) (faceA F) (faceB F) t δ)
        (conjP (TheoremT.zOf (faceU (f.value 0)) (faceV (f.value 0)))))
      (smul t (conjP (TheoremT.etaOf (faceU (f.value 0)) (faceV (f.value 0)) (faceA (f.value 0)) (faceB (f.value 0))))))≤
      g3Const P Smin Dmin*(4*(power o.certificate.error*t*t)+t*t) := by
  intro t F δ
  have h := final_face_expansion H x src hx o hr f hf P Smin Dmin (-det (faceU (f.value 0)) (faceV (f.value 0)))
    hP hu hv ha hb hS0 hS hD0 hD (by unfold pdet det; grind) he1 hsmall
  rw [footRatio_neg, firstRatio_neg, footRatio_det, firstRatio_eq_etaOf] at h
  exact h

/-- `RatioEqs` under conjugation of the ratio and its first-order term, with a hinge of the same length. -/
theorem ratioEqs_conj (z η h h' : Point Rat) (H0 H1 H2 : Rat) (hh : sq h'=sq h)
    (hR : RatioEqs z η h H0 H1 H2) : RatioEqs (conjP z) (conjP η) h' H0 H1 H2 := by
  obtain ⟨r1, r2⟩ := hR
  unfold conjP
  refine ⟨?_, ?_⟩
  · rw [hh]
    have e1 : dot (z.1, -z.2) (η.1, -η.2)=dot z η := by unfold dot; dsimp only; grind
    have e2 : sq (z.1, -z.2)=sq z := by unfold sq dot; dsimp only; grind
    rw [e1, e2]; exact r1
  · rw [hh]
    have e1 : dot (sub (z.1, -z.2) one) (η.1, -η.2)=dot (sub z one) η := by
      unfold dot sub one; dsimp only; grind
    have e2 : sq (sub (z.1, -z.2) one)=sq (sub z one) := by unfold sq dot sub one; dsimp only; grind
    rw [e1, e2]; exact r2

theorem abs_mul_self' (x : Rat) : x.abs*x.abs=x*x := by
  by_cases h : 0 ≤ x
  · rw [Rat.abs_of_nonneg h]
  · have h' : x ≤ 0 := by grind
    have e : x.abs=-x := by
      have := @Rat.abs_neg x
      rw [← this, Rat.abs_of_nonneg (by grind)]
    rw [e]; grind

/-- A hinge of the same length as a footprint edge with `n1 ≤ 8` has `n1 ≤ 16`. -/
theorem n1_le_16_of_sq (h u : Point Rat) (hh : sq h=sq u) (hu : n1 u ≤ 8) : n1 h ≤ 16 := by
  have h1 := n1_sq_le h
  have h2 : sq u ≤ n1 u*n1 u := by
    unfold n1 sq dot
    have e1 := abs_mul_self' u.1
    have e2 := abs_mul_self' u.2
    have := Rat.mul_nonneg (abs_nonneg' u.1) (abs_nonneg' u.2)
    grind
  have h3 : n1 u*n1 u ≤ 8*8 := by
    have := Rat.mul_le_mul_of_nonneg_left hu (n1_nonneg u)
    have := Rat.mul_le_mul_of_nonneg_right hu (show (0:Rat) ≤ 8 by decide +kernel)
    grind
  by_cases hc : n1 h ≤ 16
  · exact hc
  · have hc' : 16 < n1 h := by grind
    have := Rat.mul_lt_mul_of_pos_right hc' (show (0:Rat) < n1 h by grind)
    have := Rat.mul_lt_mul_of_pos_left hc' (show (0:Rat) < 16 by decide +kernel)
    grind

end ConvexUnfolding.SectionI.TheoremT
