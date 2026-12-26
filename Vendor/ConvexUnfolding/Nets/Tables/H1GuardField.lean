module

public import ConvexUnfolding.Nets.Tables.H1GuardPlacement
public import ConvexUnfolding.Nets.Unfoldings.SourceField

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The same pullback of the actual first-order field on every connected guard
face realizes the original vertex height strain. Along its retained interior
edges the pulled-back values agree at both matched corners.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionI.Fib.CT (trF trIn)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section
theorem h1_guard_field_strain (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.reference coeffHeight x=some o)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldStrain (Labels.recordInput x mask).length q (Labels.recordHeight x o mask) 0 U)
    (j : Nat) (hj : j<13) (hc : GuardConnected (srcN x) mask j) :
    let N := srcN x
    let P := h1RawTriangle (refP o) N
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    let V := exteriorFrameField (P (guardOff j)) (Q (guardOff j)) x mask ord U
    let ht := fun f k => refH o (Labels.labelAt (externalFace N f) k)
    ∀ f ∈ localGuard j, ∀ a b : Fin 3,
      2*dot (sub (corner (P f) b) (corner (P f) a)) (sub (V f b) (V f a)) =
        (ht f b-ht f a)*(ht f b-ht f a) := by
  intro N P Q V ht f hf a b
  obtain ⟨_,_,hpos⟩ := h1_guard_placement x src hx o ho mask hr q hq ord hord j hj hc
  have hf' := localGuard_bound j hj f hf
  have hs (a b : Fin 3) : 2*dot (sub (corner (Q f) b) (corner (Q f) a))
      (sub (U (exteriorTreeFace x mask f) ((ord f).index b))
        (U (exteriorTreeFace x mask f) ((ord f).index a))) = (ht f b-ht f a)*(ht f b-ht f a) := by
    have hd := hU _ (exterior_tree_lt x src hx mask hr f hf') ((ord f).index a) ((ord f).index b)
    simp only [Labels.recordHeight,hord f hf' a,hord f hf' b,Rat.zero_mul,Rat.add_zero] at hd
    simpa only [Q,ht,N,refH,corner_permute,externalFace] using hd
  exact normalized_face_strain _ _ _ _ (hpos f hf) _ _ hs a b

theorem h1_guard_field_kept (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask)) U)
    (s t : Triangle Rat) (j : Nat) (hj : j<13) (f g : Nat × Nat × Nat)
    (hadj : Dual.Adj mem3 (KeptM (srcN x) mask) (· ∈ guardFaces (srcN x) j) f g)
    (a b : Fin 3) (hc : Labels.labelAt f a=Labels.labelAt g b) :
    let V := exteriorFrameField s t x mask ord U
    V ((extFaces (srcN x)).idxOf f) a=V ((extFaces (srcN x)).idxOf g) b := by
  intro V
  let N := srcN x
  let e := extPart 2697 (extPos N) mask
  have h := decoder_step_from_guard N (Val.srcN_pos x src hx) mask j hj f g hadj
  have get (F : Nat × Nat × Nat) (hF : F∈guardFaces N j) :
      (extFaces N).getD ((extFaces N).idxOf F) (0,0,0)=F := by
    have hlt := List.idxOf_lt_length_iff.mpr (guard_face_index N j hj F hF).1
    rw [getD_lt _ hlt,List.getElem_idxOf hlt]
  have ef := get f hadj.1
  have eg := get g hadj.2.1
  have edge (z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false)
      (hk : mask.getD (extPos N z) false=true) (c d : Fin 3)
      (he : Labels.labelAt (externalFace N (I0 z).1) c=Labels.labelAt (externalFace N (I0 z).2) d) :
      V (I0 z).1 c=V (I0 z).2 d :=
    congrArg (pullVector s t) (exterior_order_field_shared x src hx mask hr U hU ord hord z hz hnp hk c d he)
  rcases h with hf|hg
  · obtain ⟨z,hz,hbit,hnp,_,_,hij⟩ := (pySel_edge_indices _ _ _).mp hf
    have he1 := congrArg Prod.fst hij
    have he2 := congrArg Prod.snd hij
    change (I0 z).1=(extFaces N).idxOf f at he1
    change (I0 z).2=(extFaces N).idxOf g at he2
    rw [← ef,← eg,← he1,← he2] at hc
    rw [← he1,← he2]
    exact edge _ hz hnp (actual_exterior_bit N mask e rfl z hz hbit) a b hc
  · obtain ⟨z,hz,hbit,hnp,_,_,hij⟩ := (pySel_edge_indices _ _ _).mp hg
    have he1 := congrArg Prod.fst hij
    have he2 := congrArg Prod.snd hij
    change (I0 z).1=(extFaces N).idxOf g at he1
    change (I0 z).2=(extFaces N).idxOf f at he2
    rw [← ef,← eg,← he1,← he2] at hc
    rw [← he1,← he2]
    exact (edge _ hz hnp (actual_exterior_bit N mask e rfl z hz hbit) b a hc.symm).symm
end
end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_field_strain
#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_field_kept
