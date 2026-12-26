module
public import ConvexUnfolding.Nets.TheoremT.SourcePairMargins
public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The labelled raw source and exterior placement orders

All corners of the source patch and the reflected exterior appear in one
rigid frame. Their actual traversal corner orders identify both the shared hinge
endpoints and the common normalization.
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

def referenceFace (P : Nat → Q2) (N : Nat) (e : W) (f : Nat) : Triangle Rat :=
  if f≤2*N then SourceFlat.face N P f else nominalLayout P N e (f-(2*N+1))

def rawOrder (N : Nat) (ordS ordE : Nat → Order) (f : Nat) : Order :=
  if f≤2*N then ordS f else ordE (f-(2*N+1))

theorem full_forward_raw_frame (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    let fi := Labels.faceInTree x m
    let N := srcN x
    SectionJ.Fib.RefTreeGeometry (Labels.recordInput x m) (Labels.recordPoint x o m) q →
    ∃ (s t : Triangle Rat) (ordS ordE : Nat → Order),
      (∀ f, f≤2*N → ∀ k : Fin 3, Labels.recordLabel x m (fi f) ((ordS f).index k)=SourceFlat.label N f k) ∧
      ExteriorOrderLabels x m ordE ∧ Nondegenerate s ∧ RootGram s t ∧
      ∀ f, f<nFaces N → ∀ k : Fin 3, corner (q (fi f)) ((rawOrder N ordS ordE f).index k)=
        normalize s t (corner (referenceFace (refP o) N e f) k) := by
  intro m fi0 N0 hq
  obtain ⟨he,hpatch,_⟩ := forward_mask_parts x src e σ β hfwd
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hfwd
  have hr := Labels.forward_route x src hx e σ β hd hσl hσt hβ
  obtain ⟨ordS,hS,hsrc⟩ := source_patch_placement x src hx m hr o href q hq hpatch
  obtain ⟨ordE,hE⟩ := exterior_record_orders x src hx m hr
  let N := srcN x
  let fi := Labels.faceInTree x m
  let s := SourceFlat.face N (refP o) 0
  let t := permute (ordS 0) (q (fi 0))
  have hs : Nondegenerate s := Rat.ne_of_gt
    (SourceFlat.reference_source_positive coeffHeight x src hx o href 0 (by omega))
  have hg : RootGram s t := rootGram_of_corner_metrics t s
    (source_order_metric x src hx m hr o q hq ordS hS 0 (by omega))
  have hext := exterior_placement x src hx m hr o href q hq hpatch ordS ordE hS hE e he hd
  refine ⟨s,t,ordS,ordE,hS,hE,hs,hg,?_⟩
  intro f hf k
  have hpos : permute (rawOrder N ordS ordE f) (q (fi f))=mapTriangle (normalize s t) (referenceFace (refP o) N e f) := by
    by_cases h : f≤2*N
    · simpa only [rawOrder,referenceFace,h,ite_true] using hsrc f h
    · let j := f-(2*N+1)
      have hj : j<1797 := by change f<2*N+1798 at hf; dsimp [j]; omega
      have hoff : j+(2*N+1)=f := by dsimp [j]; omega
      have he' := hext j hj
      change permute (ordE j) (q (fi (j+(2*N+1))))=mapTriangle (normalize s t) (nominalLayout _ N e j) at he'
      rw [hoff] at he'
      simpa only [rawOrder,referenceFace,h,ite_false,j] using he'
  change corner (q (fi f)) ((rawOrder N ordS ordE f).index k)=normalize s t (corner (referenceFace (refP o) N e f) k)
  rw [←corner_permute,hpos,corner_map]

#print axioms full_forward_raw_frame
end
end ConvexUnfolding.SectionK.SourcePairs
