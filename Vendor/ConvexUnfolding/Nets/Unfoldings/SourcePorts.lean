module

public import ConvexUnfolding.Nets.Unfoldings.SourceCapGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact source-port phases of the actual checker field
Every geometric and field input of the capped-source identity is supplied
from the same labelled checker development. The conclusion uses its actual
curvatures and moments; no nominal mass equality is imposed.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.MC
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ.Fib
  ConvexUnfolding.SectionJ.TheoremT.SourcePhase
  ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
  ConvexUnfolding.SectionG.LabelGluing
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

open Capped (mass moment)

theorem actual_source_ports (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FirstOrderField (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) q (Labels.recordHeight x o mask) U)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (own : List Nat)
    (hcut : ThreeRootCut (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (hown : IsOwnerWord (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask) own)
    (hno2 : ∀ z, Capped.src (srcN x) z → ownM own z≠2) :
    ∃ ord : Nat → Order,
      (∀ f, f≤2*srcN x → ∀ k : Fin 3,
        Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
          SourceFlat.label (srcN x) f k) ∧
      let s := SourceFlat.face (srcN x) (Ext.refP o) 0
      let t := permute (ord 0) (q (Labels.faceInTree x mask 0))
      let V := sourceFrameField s t x mask ord U
      let u := sourceU (srcN x) V
      FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
        (fun f k => Ext.refH o (SourceFlat.label (srcN x) f k)) 0 V ∧
      (∀ i, i<3 → ∀ p,
        Ext.sub2 (Capped.port (srcN x) (Ext.refP o) u i p)
          (Capped.port (srcN x) (Ext.refP o) u 2 p)=
        phaseAt ((Ext.sourcePhases (Ext.refP o)
          (mass (Capped.selected (srcN x) own 0) (Capped.curv (srcN x) (Ext.refP o) u))
          (mass (Capped.sources (srcN x)) (Capped.curv (srcN x) (Ext.refP o) u))
          (moment (Capped.selected (srcN x) own 0) (Ext.refP o) (Capped.curv (srcN x) (Ext.refP o) u)).1
          (moment (Capped.selected (srcN x) own 0) (Ext.refP o) (Capped.curv (srcN x) (Ext.refP o) u)).2
          (moment (Capped.sources (srcN x)) (Ext.refP o) (Capped.curv (srcN x) (Ext.refP o) u)).1
          (moment (Capped.sources (srcN x)) (Ext.refP o) (Capped.curv (srcN x) (Ext.refP o) u)).2).getD i (0,(0,0))) p) := by
  obtain ⟨ord,hord,hplace⟩ := source_patch_placement x src hx mask hr o href q hq hpatch
  let s := SourceFlat.face (srcN x) (Ext.refP o) 0
  let t := permute (ord 0) (q (Labels.faceInTree x mask 0))
  let V := sourceFrameField s t x mask ord U
  have hs := source_order_field_strain x src hx mask hr o q U hU.2 ord hord s t hplace
  refine ⟨ord,hord,hs,?_⟩
  have hd : Ext.det2 (Ext.sub2 (Ext.refP o 1) (Ext.refP o 0))
      (Ext.sub2 (Ext.refP o 2) (Ext.refP o 0))≠0 := by
    obtain ⟨h0,h1,h2⟩ := SourceFlat.reference_roots Ext.coeffHeight x src hx o href
    rw [h0,h1,h2]
    decide +kernel
  exact Capped.source_ports_from_strain (srcN x) (Val.srcN_pos x src hx) mask own hcut hown hno2
    (Ext.refP o) (sourceU (srcN x) V) (Ext.refH o) hd
    (reference_root_heights Ext.coeffHeight x src hx o href)
    (reference_capped_edges_nonzero Ext.coeffHeight x src hx o href)
    (capped_source_edge_strain (srcN x) (Val.srcN_pos x src hx) (Ext.refP o) (Ext.refH o) V hs)
    (source_cap_field_glue x src hx mask hr U hU.1 ord hord s t)

#print axioms actual_source_ports
end
end ConvexUnfolding.SectionJ.Development
