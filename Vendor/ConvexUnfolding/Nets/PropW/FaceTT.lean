module

public import ConvexUnfolding.Nets.PropW.FaceBody
public import ConvexUnfolding.Nets.TheoremT.FaceRatio

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# G3 in the form of TT (`ConvexUnfolding.Nets.TheoremT.FaceRatio`: `zOf`, `etaOf`)

Module `ConvexUnfolding.Nets.PropW.FaceTT`, namespace `ConvexUnfolding.SectionI.PropW`.

For a positively oriented footprint (`0 < Dmin ≤ det u v`) the footprint ratio `footRatio u v (det u v)` is TT's
`zOf u v` and the first-order ratio `firstRatio u v a b (det u v)` is TT's `etaOf u v a b` (`footRatio_eq_zOf`,
`firstRatio_eq_etaOf`). Hence:

* **`face_ratio_expansion_tt`**: `n1 (z' − zOf u v − t·etaOf u v a b) ≤ g3Const P Smin Dmin · e`, where
  `z' = finalRatio U V α β t δ = ((U·V + tαβ)/s', δ/s')`, `s' = |U|² + tα²` (W's `placeRatio` with the `+` sign);
* **`final_face_expansion_tt`**: the same for every facet of the final body of `Con.reference H x`, with
  `e = 4·2^A t² + t²`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.Interface (W)

theorem footRatio_eq_zOf (u v : Point Rat) : footRatio u v (det u v) = TheoremT.zOf u v := rfl

theorem firstRatio_eq_etaOf (u v : Point Rat) (a b : Rat) :
    firstRatio u v a b (det u v) = TheoremT.etaOf u v a b := by
  unfold firstRatio TheoremT.etaOf TheoremT.d1Of crossQ psq pdot
  apply Prod.ext
  · rfl
  · show _ = _
    simp only [sq, dot]
    grind

/-- **G3a in TT's form.** -/
theorem face_ratio_expansion_tt (u v U V : Point Rat) (a b α β t e δ P Smin Dmin : Rat)
    (hP : 1≤P) (hu : n1 u≤P) (hv : n1 v≤P) (ha : a.abs≤P) (hb : b.abs≤P) (hS0 : 0<Smin) (hS : Smin≤sq u)
    (hD0 : 0<Dmin) (hD : Dmin≤det u v) (ht0 : 0≤t) (ht1 : t≤1) (htt : t*t≤e) (he1 : e≤1)
    (hU : n1 (sub U u)≤e) (hV : n1 (sub V v)≤e) (hα : (α-a).abs≤e) (hβ : (β-b).abs≤e) (hsmall : 12*P*e≤Smin)
    (hδ : 0≤δ) (hsq : δ*δ=det U V*det U V+t*crossQ U V α β) :
    n1 (sub (sub (finalRatio U V α β t δ) (TheoremT.zOf u v)) (smul t (TheoremT.etaOf u v a b)))≤
      g3Const P Smin Dmin*e := by
  rw [← footRatio_eq_zOf, ← firstRatio_eq_etaOf]
  exact face_ratio_expansion u v U V a b α β t e δ (det u v) P Smin Dmin hP hu hv ha hb hS0 hS hD0 hD rfl
    ht0 ht1 htt he1 hU hV hα hβ hsmall hδ hsq

/-- **G3c in TT's form**: every facet of the final body of `Con.reference H x` whose reference footprint is
positively oriented (`Dmin ≤ det u v`). -/
theorem final_face_expansion_tt (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (f : LiteralStellarBirth.EFacet) (hf : f∈o.facets) (P Smin Dmin : Rat)
    (hP : 1≤P) (hu : n1 (faceU (f.value 0))≤P) (hv : n1 (faceV (f.value 0))≤P)
    (ha : (faceA (f.value 0)).abs≤P) (hb : (faceB (f.value 0)).abs≤P)
    (hS0 : 0<Smin) (hS : Smin≤sq (faceU (f.value 0))) (hD0 : 0<Dmin) (hD : Dmin≤det (faceU (f.value 0)) (faceV (f.value 0)))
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
        (TheoremT.zOf (faceU (f.value 0)) (faceV (f.value 0))))
      (smul t (TheoremT.etaOf (faceU (f.value 0)) (faceV (f.value 0)) (faceA (f.value 0)) (faceB (f.value 0)))))≤
      g3Const P Smin Dmin*(4*(power o.certificate.error*t*t)+t*t) := by
  intro t F δ
  rw [← footRatio_eq_zOf, ← firstRatio_eq_etaOf]
  exact final_face_expansion H x src hx o hr f hf P Smin Dmin (det (faceU (f.value 0)) (faceV (f.value 0)))
    hP hu hv ha hb hS0 hS hD0 hD rfl he1 hsmall

end ConvexUnfolding.SectionI.PropW
