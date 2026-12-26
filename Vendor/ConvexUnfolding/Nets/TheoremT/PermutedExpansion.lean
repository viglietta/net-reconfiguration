module

public import ConvexUnfolding.Nets.TheoremT.PermutedFacet

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The face expansion with arbitrary corner order and side
The original facet supplies its positive spatial area; reordered corner values
supply the ratios. A Boolean side applies the same conjugation to the reference,
first-order, and body ratios.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI

def refZ7 (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order) (flip : Nat → Bool)
    (i : Nat) : Point Rat :=
  signMap (flip i) (absZ (faceU (permValue (ord i) ((fac i).value 0)))
    (faceV (permValue (ord i) ((fac i).value 0))))

def refEta7 (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order) (flip : Nat → Bool)
    (i : Nat) : Point Rat :=
  let R := permValue (ord i) ((fac i).value 0)
  signMap (flip i) (absEta (faceU R) (faceV R) (faceA R) (faceB R))

def bodZ7 (t : Rat) (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order)
    (flip : Nat → Bool) (i : Nat) : Point Rat :=
  let F := permValue (ord i) ((fac i).value t)
  signMap (flip i) (finalRatio (faceU F) (faceV F) (faceA F) (faceB F) t
    (2*PointwiseEvaluation.value t (LiteralBodyCertificate.physicalArea (fac i))))

def bodSigma7 (t : Rat) (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order)
    (flip : Nat → Bool) (i : Nat) : Point Rat :=
  sub (sub (bodZ7 t fac ord flip i) (refZ7 fac ord flip i))
    (smul t (refEta7 fac ord flip i))

theorem perm_face_bounds (p : Order) (R F : PointwiseStellarAlgebra.Facet) (M t : Rat) (ht : 0≤t)
    (c0x : (F.p0.x-R.p0.x).abs≤M) (c0y : (F.p0.y-R.p0.y).abs≤M) (c0z : (F.p0.z-R.p0.z).abs≤M)
    (c1x : (F.p1.x-R.p1.x).abs≤M) (c1y : (F.p1.y-R.p1.y).abs≤M) (c1z : (F.p1.z-R.p1.z).abs≤M)
    (c2x : (F.p2.x-R.p2.x).abs≤M) (c2y : (F.p2.y-R.p2.y).abs≤M) (c2z : (F.p2.z-R.p2.z).abs≤M) :
    n1 (sub (faceU (permValue p F)) (faceU (permValue p R)))≤4*M+t*t ∧
    n1 (sub (faceV (permValue p F)) (faceV (permValue p R)))≤4*M+t*t ∧
    (faceA (permValue p F)-faceA (permValue p R)).abs≤4*M+t*t ∧
    (faceB (permValue p F)-faceB (permValue p R)).abs≤4*M+t*t := by
  cases p with
  | abc => exact face_bounds _ _ M t ht c0x c0y c0z c1x c1y c1z c2x c2y c2z
  | acb => exact face_bounds _ _ M t ht c0x c0y c0z c2x c2y c2z c1x c1y c1z
  | bac => exact face_bounds _ _ M t ht c1x c1y c1z c0x c0y c0z c2x c2y c2z
  | bca => exact face_bounds _ _ M t ht c1x c1y c1z c2x c2y c2z c0x c0y c0z
  | cab => exact face_bounds _ _ M t ht c2x c2y c2z c0x c0y c0z c1x c1y c1z
  | cba => exact face_bounds _ _ M t ht c2x c2y c2z c1x c1y c1z c0x c0y c0z

theorem permuted_final_expansion (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (f : LiteralStellarBirth.EFacet) (hf : f∈o.facets) (p : Order) (P Smin Dmin : Rat)
    (hP : 1≤P) (hu : n1 (faceU (permValue p (f.value 0)))≤P)
    (hv : n1 (faceV (permValue p (f.value 0)))≤P)
    (ha : (faceA (permValue p (f.value 0))).abs≤P) (hb : (faceB (permValue p (f.value 0))).abs≤P)
    (hS0 : 0<Smin) (hS : Smin≤sq (faceU (permValue p (f.value 0))))
    (hD0 : 0<Dmin) (hD : Dmin≤(det (faceU (permValue p (f.value 0))) (faceV (permValue p (f.value 0)))).abs)
    (he1 : 4*(power o.certificate.error*tSched H x*tSched H x)+tSched H x*tSched H x≤1)
    (hsmall : 12*P*(4*(power o.certificate.error*tSched H x*tSched H x)+tSched H x*tSched H x)≤Smin) :
    let t := tSched H x
    let R := permValue p (f.value 0)
    let F := permValue p (f.value t)
    let δ := 2*PointwiseEvaluation.value t (LiteralBodyCertificate.physicalArea f)
    n1 (sub (sub (finalRatio (faceU F) (faceV F) (faceA F) (faceB F) t δ)
      (absZ (faceU R) (faceV R))) (smul t (absEta (faceU R) (faceV R) (faceA R) (faceB R))))≤
      g3Const P Smin Dmin*(4*(power o.certificate.error*t*t)+t*t) := by
  intro t R F δ
  let M := power o.certificate.error*t*t
  obtain ⟨q,hq,_,_,_,_,_,_,_,_,_,hsem,_,_,harea⟩ :=
    Con.construct_spec x src hx (compressionBits (H x)) (1/power (reliefExponent (H x)))
  have eq := Con.output_unique _ _ _ o q hr hq
  subst eq
  have hdom := Con.physical_domain H x o hr
  have ht := squeeze_le_one (Con.schedule H x).k
  have hM0 : 0≤M := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (power_pos o.certificate.error)) ht.1) ht.1
  have c0 := corner_near o.facets o.certificate hsem t hdom f hf f.p0 (Or.inl rfl)
  have c1 := corner_near o.facets o.certificate hsem t hdom f hf f.p1 (Or.inr (Or.inl rfl))
  have c2 := corner_near o.facets o.certificate hsem t hdom f hf f.p2 (Or.inr (Or.inr rfl))
  obtain ⟨hU,hV,hA,hB⟩ := perm_face_bounds p (f.value 0) (f.value t) M t ht.1
    c0.1 c0.2.1 c0.2.2 c1.1 c1.2.1 c1.2.2 c2.1 c2.2.1 c2.2.2
  have har := (harea (Con.squeezeOf (Con.schedule H x).k) hdom f hf).2.2.2.1
  have hid := area_identity _ f _ har
  have hid' : δ*δ=det (faceU F) (faceV F)*det (faceU F) (faceV F)+
      t*crossQ (faceU F) (faceV F) (faceA F) (faceB F) := by
    change δ*δ=det (faceU (permValue p (f.value t))) (faceV (permValue p (f.value t)))*
      det (faceU (permValue p (f.value t))) (faceV (permValue p (f.value t)))+
      t*crossQ (faceU (permValue p (f.value t))) (faceV (permValue p (f.value t)))
        (faceA (permValue p (f.value t))) (faceB (permValue p (f.value t)))
    rw [perm_det_square, perm_crossQ]
    exact hid.2
  have htt : t*t≤4*M+t*t := by grind
  exact face_ratio_expansion (faceU R) (faceV R) (faceU F) (faceV F) (faceA R) (faceB R) (faceA F) (faceB F)
    t (4*M+t*t) δ (det (faceU R) (faceV R)).abs P Smin Dmin hP hu hv ha hb hS0 hS hD0 hD
    (abs_mul_self' _) ht.1 ht.2 htt he1 hU hV hA hB hsmall hid.1 hid'

theorem signed_final_expansion (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order) (flip : Nat → Bool) (i : Nat)
    (hf : fac i∈o.facets) (P Smin Dmin : Rat)
    (hP : 1≤P) (hu : n1 (faceU (permValue (ord i) ((fac i).value 0)))≤P)
    (hv : n1 (faceV (permValue (ord i) ((fac i).value 0)))≤P)
    (ha : (faceA (permValue (ord i) ((fac i).value 0))).abs≤P)
    (hb : (faceB (permValue (ord i) ((fac i).value 0))).abs≤P)
    (hS0 : 0<Smin) (hS : Smin≤sq (faceU (permValue (ord i) ((fac i).value 0))))
    (hD0 : 0<Dmin) (hD : Dmin≤(det (faceU (permValue (ord i) ((fac i).value 0)))
      (faceV (permValue (ord i) ((fac i).value 0)))).abs)
    (he1 : 4*(power o.certificate.error*tSched H x*tSched H x)+tSched H x*tSched H x≤1)
    (hsmall : 12*P*(4*(power o.certificate.error*tSched H x*tSched H x)+tSched H x*tSched H x)≤Smin) :
    n1 (bodSigma7 (tSched H x) fac ord flip i)≤
      g3Const P Smin Dmin*(4*(power o.certificate.error*tSched H x*tSched H x)+tSched H x*tSched H x) := by
  unfold bodSigma7 bodZ7 refZ7 refEta7
  rw [signMap_residual]
  exact permuted_final_expansion H x src hx o hr (fac i) hf (ord i) P Smin Dmin
    hP hu hv ha hb hS0 hS hD0 hD he1 hsmall

#print axioms permuted_final_expansion
#print axioms signed_final_expansion

end ConvexUnfolding.SectionJ.TheoremT
