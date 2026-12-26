module

public import ConvexUnfolding.Nets.PropW.FaceAlgebra
public import ConvexUnfolding.Nets.Body.Spec
public import ConvexUnfolding.Nets.FixedSupport.SignedRow

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G3c: the shape-ratio expansion holds on every facet of the final body

Module `ConvexUnfolding.Nets.PropW.FaceBody`, namespace `ConvexUnfolding.SectionI.PropW`.

For every valid word `x`, every `H`, `o` with `Con.reference H x = some o`, the scheduled squeeze
`s = squeezeOf (schedule H x).k`, `t = s²`, and every facet `f ∈ o.facets`:

* `corner_near`: each coordinate of each corner of `f` at `t` is within `M = 2^A t²` of its reference
  value (`f.value 0`), from `checkBody`'s `SemanticBounds` (CON's `construct_spec`);
* `area_identity`: the record area `δ = 2·value t (physicalArea f)` satisfies `δ ≥ 0` and
  `δ² = det(U,V)² + t·|αV − βU|²` (from the inherited `IsSpatialArea`);
* **`final_face_expansion : FinalFaceStatement`** (G3c): with `e = 4M + t²`,
  `n1 (z'_f − z_f − t·z₁_f) ≤ g3Const P Smin Dmin · e`, for any reference-level data bounds
  `P, Smin, Dmin` of the face and the smallness conditions `e ≤ 1`, `12 P e ≤ Smin`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.AnnotatedFiniteFamily
open ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionB.FiniteSchedule (reliefExponent compressionBits)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.RationalArea

theorem bounded_abs (x M : Rat) (h : Bounded x M) : x.abs ≤ M := abs_le_of x M h.1 h.2

/-- Each coordinate of a corner of a facet of a checked body is within `2^A u²` of its reference value. -/
theorem corner_near (fs : List EFacet) (cert : Certificate) (hs : SemanticBounds fs cert)
    (u : Rat) (hu : InDomain cert.domain u) (f : EFacet) (hf : f∈fs) (e : ExprSafety.E3)
    (he : e=f.p0 ∨ e=f.p1 ∨ e=f.p2) :
    (PointwiseEvaluation.value u e.x-PointwiseEvaluation.value 0 e.x).abs≤power cert.error*u*u ∧
    (PointwiseEvaluation.value u e.y-PointwiseEvaluation.value 0 e.y).abs≤power cert.error*u*u ∧
    (PointwiseEvaluation.value u e.z-PointwiseEvaluation.value 0 e.z).abs≤power cert.error*u*u := by
  have hc := Con.coordinate_of_corner fs f hf e he
  rw [SectionH.FixedSupport.value_zero_jet, SectionH.FixedSupport.value_zero_jet,
    SectionH.FixedSupport.value_zero_jet]
  exact ⟨bounded_abs _ _ (Con.bounded_of_coordinate fs cert hs u hu _ hc.1).2,
    bounded_abs _ _ (Con.bounded_of_coordinate fs cert hs u hu _ hc.2.1).2,
    bounded_abs _ _ (Con.bounded_of_coordinate fs cert hs u hu _ hc.2.2).2⟩

theorem abs_diff2 (x x0 y y0 M : Rat) (hx : (x-x0).abs≤M) (hy : (y-y0).abs≤M) :
    ((y-x)-(y0-x0)).abs≤2*M := by
  have := abs_sub_le (y-y0) (x-x0)
  have e : (y-x)-(y0-x0) = (y-y0)-(x-x0) := by grind
  rw [e]; grind

/-- The doubled area identity of a facet, in plane coordinates. -/
theorem area_identity (s : Rat) (f : EFacet) (A : Rat) (h : PointwiseSpatialArea.IsSpatialArea s f A) :
    0≤2*A ∧ (2*A)*(2*A)=pdet (faceU (f.value (s*s))) (faceV (f.value (s*s)))*
        pdet (faceU (f.value (s*s))) (faceV (f.value (s*s)))+
      (s*s)*crossQ (faceU (f.value (s*s))) (faceV (f.value (s*s))) (faceA (f.value (s*s)))
        (faceB (f.value (s*s))) := by
  obtain ⟨h0,h1⟩ := h
  refine ⟨by grind,?_⟩
  rw [h1]
  generalize f.value (s*s) = F
  delta sq3 dot3 cross3 SectionB.RationalCircuitIdentities.physicalPoint sub3
  unfold pdet faceU faceV faceA faceB crossQ
  dsimp only
  grind

theorem squeeze_le_one (k : Nat) : 0≤Con.squeezeOf k*Con.squeezeOf k ∧ Con.squeezeOf k*Con.squeezeOf k≤1 := by
  have hp := power_pos k
  have h1 := power_one_le k
  have hs0 : 0<Con.squeezeOf k := by unfold Con.squeezeOf; exact inverse_positive _ hp
  have hs1 : Con.squeezeOf k≤1 := by
    unfold Con.squeezeOf
    have hi : power k*(1/power k)=1 := by have := power_ne_zero k; grind
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (inverse_positive _ hp))
    grind
  refine ⟨Rat.mul_nonneg (Rat.le_of_lt hs0) (Rat.le_of_lt hs0),?_⟩
  have := Rat.mul_le_mul_of_nonneg_left hs1 (Rat.le_of_lt hs0)
  grind

/-- Edge and height perturbations of a facet from its corner perturbations. -/
theorem face_bounds (R F : PointwiseStellarAlgebra.Facet) (M t : Rat) (ht : 0≤t)
    (c0x : (F.p0.x-R.p0.x).abs≤M) (c0y : (F.p0.y-R.p0.y).abs≤M) (c0z : (F.p0.z-R.p0.z).abs≤M)
    (c1x : (F.p1.x-R.p1.x).abs≤M) (c1y : (F.p1.y-R.p1.y).abs≤M) (c1z : (F.p1.z-R.p1.z).abs≤M)
    (c2x : (F.p2.x-R.p2.x).abs≤M) (c2y : (F.p2.y-R.p2.y).abs≤M) (c2z : (F.p2.z-R.p2.z).abs≤M) :
    n1 (sub (faceU F) (faceU R))≤4*M+t*t ∧ n1 (sub (faceV F) (faceV R))≤4*M+t*t ∧
    (faceA F-faceA R).abs≤4*M+t*t ∧ (faceB F-faceB R).abs≤4*M+t*t := by
  have htt := Rat.mul_nonneg ht ht
  have a1 := abs_diff2 _ _ _ _ M c0x c1x
  have a2 := abs_diff2 _ _ _ _ M c0y c1y
  have a3 := abs_diff2 _ _ _ _ M c0x c2x
  have a4 := abs_diff2 _ _ _ _ M c0y c2y
  have a5 := abs_diff2 _ _ _ _ M c0z c1z
  have a6 := abs_diff2 _ _ _ _ M c0z c2z
  have hM : 0≤M := Rat.le_trans (abs_nonneg' _) c0x
  unfold n1 faceU faceV faceA faceB
  rw [sub_fst', sub_snd', sub_fst', sub_snd']
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> grind

/-- **G3c.** The per-face shape-ratio expansion on every facet of the final body. -/
theorem final_face_expansion : FinalFaceStatement := by
  intro H x src hx o hr f hf P Smin Dmin D
  intro t M R F δ hP hu hv ha hb hS0 hS hD0 hD hDD he1 hsmall
  obtain ⟨p,hp,_,_,_,_,_,_,_,_,_,hsem,_,_,harea⟩ :=
    Con.construct_spec x src hx (compressionBits (H x)) (1/power (reliefExponent (H x)))
  have e := Con.output_unique _ _ _ o p hr hp
  subst e
  have hdom := Con.physical_domain H x o hr
  have ht := squeeze_le_one (Con.schedule H x).k
  have hM0 : 0≤M := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (power_pos o.certificate.error)) ht.1) ht.1
  -- corner bounds
  have c0 := corner_near o.facets o.certificate hsem t hdom f hf f.p0 (Or.inl rfl)
  have c1 := corner_near o.facets o.certificate hsem t hdom f hf f.p1 (Or.inr (Or.inl rfl))
  have c2 := corner_near o.facets o.certificate hsem t hdom f hf f.p2 (Or.inr (Or.inr rfl))
  obtain ⟨hU,hV,hA,hB⟩ := face_bounds R F M t ht.1 c0.1 c0.2.1 c0.2.2 c1.1 c1.2.1 c1.2.2 c2.1 c2.2.1 c2.2.2
  -- the area identity
  have har := (harea (Con.squeezeOf (Con.schedule H x).k) hdom f hf).2.2.2.1
  have hid := area_identity _ f _ har
  have htt : t*t≤4*M+t*t := by grind
  exact face_ratio_expansion (faceU R) (faceV R) (faceU F) (faceV F) (faceA R) (faceB R) (faceA F) (faceB F)
    t (4*M+t*t) δ D P Smin Dmin hP hu hv ha hb hS0 hS hD0 hD hDD ht.1 ht.2 htt he1 hU hV hA hB hsmall
    hid.1 hid.2

end ConvexUnfolding.SectionI.PropW
