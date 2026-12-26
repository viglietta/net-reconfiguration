module
public import ConvexUnfolding.Nets.TheoremT.MixedPairKernel
public import ConvexUnfolding.Nets.TheoremT.MixedAxisCoverage

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source and exterior pairs without a common root

The finite table supplies a strict separating side of the two reference
triangles. Their common coordinate lattice supplies the uniform area margin,
and their common rigid frame transports this margin into the checker's records.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.SourcePairs
noncomputable section

theorem mixed_pair_margins (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (e : W) (hd : SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e=true)
    (f g : Nat) (hf : f≤2*srcN x) (hg : g<1797) (hnosh : NoCommonRoot (srcN x) f g) :
    let S := face (srcN x) (refP o) f
    let E := nominalLayout (refP o) (srcN x) e g
    MarginedAxis (sideGap x) S E ∨ MarginedAxis (sideGap x) E S :=
  mixed_pair_margins_of_rows mixed_row_checked x src hx o href e hd f g hf hg hnosh

theorem forward_mixed_pair (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2)
    (hbound : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V)
    (f g : Nat) (hf : f≤2*srcN x) (hg : g<1797) (hh : NoCommonRoot (srcN x) f g) :
    let fi := Labels.faceInTree x (FwdC.fwd (Labels.mesh x) x e σ β)
    let q := g+(2*srcN x+1)
    FwdB.CertAny Lay V (AdmW 4) (fi f) (fi q) (sideGap x) (rowGap x) ∨
    FwdB.CertAny Lay V (AdmW 4) (fi q) (fi f) (sideGap x) (rowGap x) :=
  forward_mixed_pair_of_rows mixed_row_checked x src e σ β hfwd Lay V hbound f g hf hg hh

#print axioms forward_mixed_pair
end
end ConvexUnfolding.SectionK.MixedFaces
