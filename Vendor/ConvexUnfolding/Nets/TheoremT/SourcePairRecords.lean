module
public import ConvexUnfolding.Nets.TheoremT.SourceRawFrame

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Nonincident source pairs in the actual forward certificate

All corners of the source patch and the reflected exterior appear in one
rigid frame. A signed axis with a strict reference gap gives a three-corner
certificate in the checker’s own record and corner orders.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourcePairs
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
noncomputable section

theorem full_forward_frame (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2)
    (hbound : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    ∃ (o : SectionD.BinarySourceAssembly.Output) (s t : Triangle Rat) (ord : Nat → Order),
      Con.reference coeffHeight x=some o ∧ Nondegenerate s ∧ RootGram s t ∧
      ∀ f, f<nFaces (srcN x) → ∀ k : Fin 3, corner (Lay (Labels.faceInTree x m f)) ((ord f).index k)=
        normalize s t (corner (referenceFace (refP o) (srcN x) e f) k) := by
  intro m
  obtain ⟨o,q,U,href,hq,_,rfl,rfl⟩ := hbound
  obtain ⟨s,t,ordS,ordE,_,_,hs,hg,hframe⟩ := full_forward_raw_frame x src e σ β hfwd o href q hq
  let fi := Labels.faceInTree x m
  let p := rawOrder (srcN x) ordS ordE
  refine ⟨o,s,t,(fun f => Labels.composeOrder (signedOrder q (fi f)) (p f)),href,hs,hg,?_⟩
  intro f hf k
  simp only [Labels.composeOrder_index,signedOrder_index]
  change corner (CP.pX (FwdB2.sgnP q) q (fi f)) (CP.sel (FwdB2.sgnP q (fi f)) ((p f).index k))=_
  rw [ordered_corner]
  exact hframe f hf k

theorem forward_source_pair (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2)
    (hbound : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V)
    (f g : Nat) (hf : f≤2*srcN x) (hg : g≤2*srcN x) (hh : NoShared (srcN x) f g) :
    let fi := Labels.faceInTree x (FwdC.fwd (Labels.mesh x) x e σ β)
    FwdB.CertAny Lay V (AdmW 4) (fi f) (fi g) (sideGap x) (rowGap x) ∨
    FwdB.CertAny Lay V (AdmW 4) (fi g) (fi f) (sideGap x) (rowGap x) := by
  intro fi
  obtain ⟨o,s,t,ord,href,hs,hgram,hp⟩ := full_forward_frame x src e σ β hfwd Lay V hbound
  have srcpos (q : Nat) (hq : q≤2*srcN x) (k : Fin 3) :
      corner (Lay (fi q)) ((ord q).index k)=normalize s t (corner (SourceFlat.face (srcN x) (refP o) q) k) := by
    simpa only [referenceFace,hq,ite_true] using hp q (by unfold nFaces; omega) k
  exact (source_pair_margins x src hfwd.1 o href f g hf hg hh).imp
    (fun h => axis_certificate s t hs hgram _ _ _ _ h Lay V (fi f) (fi g) (ord f) (ord g) (srcpos f hf) (srcpos g hg))
    (fun h => axis_certificate s t hs hgram _ _ _ _ h Lay V (fi g) (fi f) (ord g) (ord f) (srcpos g hg) (srcpos f hf))

#print axioms forward_source_pair
end
end ConvexUnfolding.SectionK.SourcePairs
