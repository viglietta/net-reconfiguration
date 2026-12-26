module

public import ConvexUnfolding.Nets.TheoremT.SignedRatio
public import ConvexUnfolding.Development.MaskPermutation
public import ConvexUnfolding.Nets.PropW.FaceBody

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Facet estimates in every corner order
The permutation changes only values, never membership in the constructor facet
list. The positive physical area always comes from the original facet.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI

def permValue (p : Order) (F : PointwiseStellarAlgebra.Facet) : PointwiseStellarAlgebra.Facet :=
  match p with
  | .abc => F
  | .acb => ⟨F.p0, F.p2, F.p1, F.normal⟩
  | .bac => ⟨F.p1, F.p0, F.p2, F.normal⟩
  | .bca => ⟨F.p1, F.p2, F.p0, F.normal⟩
  | .cab => ⟨F.p2, F.p0, F.p1, F.normal⟩
  | .cba => ⟨F.p2, F.p1, F.p0, F.normal⟩

theorem perm_det_square (p : Order) (F : PointwiseStellarAlgebra.Facet) :
    det (faceU (permValue p F)) (faceV (permValue p F)) *
      det (faceU (permValue p F)) (faceV (permValue p F)) =
    det (faceU F) (faceV F) * det (faceU F) (faceV F) := by
  cases p <;> unfold permValue faceU faceV det <;> simp only <;> grind

theorem perm_crossQ (p : Order) (F : PointwiseStellarAlgebra.Facet) :
    crossQ (faceU (permValue p F)) (faceV (permValue p F))
      (faceA (permValue p F)) (faceB (permValue p F)) =
    crossQ (faceU F) (faceV F) (faceA F) (faceB F) := by
  cases p <;> unfold permValue faceU faceV faceA faceB crossQ <;> simp only <;> grind

theorem perm_corners_ref (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x = some o) (f : LiteralStellarBirth.EFacet) (hf : f ∈ o.facets) (p : Order) :
    ∃ a b c, a < Con.vertexCount o ∧ b < Con.vertexCount o ∧ c < Con.vertexCount o ∧
      (permValue p (f.value 0)).p0 = Con.refPoint o a ∧
      (permValue p (f.value 0)).p1 = Con.refPoint o b ∧
      (permValue p (f.value 0)).p2 = Con.refPoint o c := by
  obtain ⟨a,b,c,ha,hb,hc,e0,e1,e2⟩ := facet_corners_ref H x src hx o hr f hf
  cases p
  · exact ⟨a,b,c,ha,hb,hc,e0,e1,e2⟩
  · exact ⟨a,c,b,ha,hc,hb,e0,e2,e1⟩
  · exact ⟨b,a,c,hb,ha,hc,e1,e0,e2⟩
  · exact ⟨b,c,a,hb,hc,ha,e1,e2,e0⟩
  · exact ⟨c,a,b,hc,ha,hb,e2,e0,e1⟩
  · exact ⟨c,b,a,hc,hb,ha,e2,e1,e0⟩

theorem facet_det_ne (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x = some o) (f : LiteralStellarBirth.EFacet) (hf : f ∈ o.facets) :
    det (faceU (f.value 0)) (faceV (f.value 0)) ≠ 0 := by
  obtain ⟨q,hq,_,_,_,_,_,_,_,_,_,_,_,_,harea⟩ :=
    Con.construct_spec x src hx (compressionBits (H x)) (1 / power (reliefExponent (H x)))
  have he := Con.output_unique _ _ _ o q hr hq
  subst he
  have hd : AnalyticCircuit.InDomain o.certificate.domain ((0 : Rat) * 0) := by
    simpa using AnalyticCircuit.domain_zero o.certificate.domain
  have ar := harea 0 hd f hf
  have ha := ar.2.2.1
  have hid := (area_identity 0 f _ ar.2.2.2.1).2
  simp only [Rat.zero_mul, Rat.mul_zero, Rat.add_zero] at ha hid
  change (2 * PointwiseEvaluation.value 0 (LiteralBodyCertificate.physicalArea f)) *
      (2 * PointwiseEvaluation.value 0 (LiteralBodyCertificate.physicalArea f)) =
    det (faceU (f.value 0)) (faceV (f.value 0)) * det (faceU (f.value 0)) (faceV (f.value 0)) at hid
  intro hz
  rw [hz] at hid
  have hp := Rat.mul_pos (show 0 < 2 * PointwiseEvaluation.value 0 (LiteralBodyCertificate.physicalArea f) by grind)
    (show 0 < 2 * PointwiseEvaluation.value 0 (LiteralBodyCertificate.physicalArea f) by grind)
  grind

theorem perm_det_ne (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x = some o) (f : LiteralStellarBirth.EFacet) (hf : f ∈ o.facets) (p : Order) :
    det (faceU (permValue p (f.value 0))) (faceV (permValue p (f.value 0))) ≠ 0 := by
  have hn := facet_det_ne H x src hx o hr f hf
  have he := perm_det_square p (f.value 0)
  intro hz
  rw [hz] at he
  have hzero : det (faceU (f.value 0)) (faceV (f.value 0)) *
      det (faceU (f.value 0)) (faceV (f.value 0)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp hzero with h | h <;> exact hn h

theorem sq_pos_of_det_ne (u v : Point Rat) (hd : det u v ≠ 0) : 0 < sq u := by
  have hs := sq_nonneg' u
  have hn : sq u ≠ 0 := by
    intro hz
    have he := (sq_zero_iff u).mp hz
    rw [he] at hd
    exact hd (by unfold zero det; grind)
  grind

theorem perm_facet_bits (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x = some o) (f : LiteralStellarBirth.EFacet) (hf : f ∈ o.facets) (p : Order) :
    DminC o ≤ (det (faceU (permValue p (f.value 0))) (faceV (permValue p (f.value 0)))).abs ∧
      SminC4 o ≤ sq (faceU (permValue p (f.value 0))) := by
  obtain ⟨a,b,c,ha,hb,hc,e0,e1,e2⟩ := perm_corners_ref H x src hx o hr f hf p
  obtain ⟨ax,ay⟩ := refPoint_xy_bits o a ha
  obtain ⟨bx,by'⟩ := refPoint_xy_bits o b hb
  obtain ⟨cx,cy⟩ := refPoint_xy_bits o c hc
  have hn := perm_det_ne H x src hx o hr f hf p
  have hp := sq_pos_of_det_ne _ _ hn
  have hd : det (faceU (permValue p (f.value 0))) (faceV (permValue p (f.value 0))) =
      ((Con.refPoint o b).x-(Con.refPoint o a).x)*((Con.refPoint o c).y-(Con.refPoint o a).y)-
      ((Con.refPoint o b).y-(Con.refPoint o a).y)*((Con.refPoint o c).x-(Con.refPoint o a).x) := by
    unfold det faceU faceV
    rw [e0,e1,e2]
  have hs : sq (faceU (permValue p (f.value 0))) =
      ((Con.refPoint o b).x-(Con.refPoint o a).x)*((Con.refPoint o b).x-(Con.refPoint o a).x)+
      ((Con.refPoint o b).y-(Con.refPoint o a).y)*((Con.refPoint o b).y-(Con.refPoint o a).y) := by
    unfold sq dot faceU
    rw [e0,e1]
  unfold DminC SminC4
  rw [hd] at hn ⊢
  rw [hs] at hp ⊢
  constructor
  · by_cases hpos : 0 ≤ ((Con.refPoint o b).x-(Con.refPoint o a).x)*((Con.refPoint o c).y-(Con.refPoint o a).y)-
        ((Con.refPoint o b).y-(Con.refPoint o a).y)*((Con.refPoint o c).x-(Con.refPoint o a).x)
    · rw [Rat.abs_of_nonneg hpos]
      exact det2_gap _ _ _ _ _ _ _ ax bx cx ay by' cy (by grind)
    · rw [abs_eq_neg_of_nonpos _ (by grind)]
      have hswap := det2_gap _ _ _ _ _ _ _ ax cx bx ay cy by'
        (show 0 < ((Con.refPoint o c).x-(Con.refPoint o a).x)*((Con.refPoint o b).y-(Con.refPoint o a).y)-
          ((Con.refPoint o c).y-(Con.refPoint o a).y)*((Con.refPoint o b).x-(Con.refPoint o a).x) by grind)
      grind
  · exact sq2_gap4 _ _ _ _ _ ax bx ay by' hp

theorem perm_facet_box (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x = some o) (f : LiteralStellarBirth.EFacet) (hf : f ∈ o.facets) (p : Order) :
    n1 (faceU (permValue p (f.value 0))) ≤ 8 ∧ n1 (faceV (permValue p (f.value 0))) ≤ 8 ∧
      (faceA (permValue p (f.value 0))).abs ≤ 8 ∧ (faceB (permValue p (f.value 0))).abs ≤ 8 := by
  obtain ⟨a,b,c,_,_,_,e0,e1,e2⟩ := perm_corners_ref H x src hx o hr f hf p
  obtain ⟨ax,ay,az⟩ := refPoint_box H x src hx o hr a
  obtain ⟨bx,by',bz⟩ := refPoint_box H x src hx o hr b
  obtain ⟨cx,cy,cz⟩ := refPoint_box H x src hx o hr c
  unfold faceU faceV faceA faceB n1
  rw [e0,e1,e2]
  have h1 := abs_diff_le _ _ _ ax bx
  have h2 := abs_diff_le _ _ _ ay by'
  have h3 := abs_diff_le _ _ _ ax cx
  have h4 := abs_diff_le _ _ _ ay cy
  have h5 := abs_diff_le _ _ _ az bz
  have h6 := abs_diff_le _ _ _ az cz
  exact ⟨by grind,by grind,by grind,by grind⟩

#print axioms perm_facet_bits
#print axioms perm_facet_box

end ConvexUnfolding.SectionJ.TheoremT

