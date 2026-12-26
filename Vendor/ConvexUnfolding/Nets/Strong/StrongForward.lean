module

public import ConvexUnfolding.Nets.Strong.Class1

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `StrongForwardSpec` from per-pair closed contact; the class-1 pairs from X2⁺

Module `ConvexUnfolding.Nets.Strong.StrongForward`,
namespace `ConvexUnfolding.SectionI.Strong.StrongForward`.

Proved:

* **`strongForward_of_contact`** (the wrapper): SL2's strong-only hypothesis
  `Hyp.StrongForwardSpec mesh extWS` follows from FIB's weak `UbForwardSpec` and
  `StrongForwardContactSpec`. The latter says: for every `extWS`-accepted `e`, padded solution
  `σ` and routing bits `β`, the forward mask has *one* rational development in the original
  numbering, with the retained hinges glued, the physical metrics and disjoint interiors,
  whose closed triangles meet pairwise only in the union-find glued part. The per-pair proof
  may be anything: a `GlueCert` (`contactGlued_of_cert`), a strict certificate, the hinge
  certificate, the fan certificate, or the class-1 argument below.
* **`class1_forward`**: for an `extWS`-accepted `e` (so X2⁺ holds), a weakly accepted forward
  mask and any of its developments, every pair of faces of one assembly of `Ext.asmData`
  satisfies the contact condition. The inputs are EXT's `h1`/`hasm`, `hParse` and
  `NGForward.AsmMatchSpec`. So `StrongForwardContactSpec` reduces to the pairs that are *not*
  inside one assembly: classes 2 and 3, hinges, and fans.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.StrongForward

open Complexity
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib (UbForwardSpec)
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.Strong.NGForward (fwd AsmMatchSpec)
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA)

/-- Per-pair closed contact for one development of every forward mask. -/
def StrongForwardContactSpec (mesh : W → Mesh) (extWS : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extWS x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    ∃ q : Nat → Triangle Rat, MaskGlued (mesh x) (fwd mesh x e σ β) q ∧
      (∀ f, f<(mesh x).faces.length → Develops (q f) (faceAt (mesh x) f).triangle) ∧
      PairwiseDisjoint (mesh x).faces.length q ∧
      ∀ f g, f<(mesh x).faces.length → g<(mesh x).faces.length → f≠g →
        ContactGlued (q f) (q g) (fun c => meshGlueB (mesh x) (fwd mesh x e σ β) f g c.val)

/-- **The wrapper**: per-pair closed contact gives SL2's `StrongForwardSpec`. -/
theorem strongForward_of_contact (mesh : W → Mesh) (x1W asmW bodyW : W → W)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hUbF : UbForwardSpec mesh (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hc : StrongForwardContactSpec mesh (Exterior.extWSOf x1W asmW bodyW)) :
    Hyp.StrongForwardSpec mesh (Exterior.extWSOf x1W asmW bodyW) := by
  intro x src hp e σ β he hσ hT hβ
  have hw := hUbF x src hp e σ β (Exterior.extAccOf_strong_weak x1W asmW bodyW hasm x e he) hσ hT hβ
  obtain ⟨q, hg, hd, hpd, hcc⟩ := hc x src hp e σ β he hσ hT hβ
  have hs := Restrict.strong_of_contact _ _ hw q hg hd hpd hcc
  rw [StrongTarget.check_eq, hw, Bool.true_and] at hs
  exact hs

/-- **Class-1 pairs of the forward mask** (prose Lemma 3.2 "if"), from X2⁺ at `e`. -/
theorem class1_forward (mesh : W → Mesh) (x1 : W → W → Bool) (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (bodyW x)=some (mesh x))
    (hM : AsmMatchSpec mesh)
    (x : W) (src : BinarySource.Source) (hp : BinarySource.parse x=some src) (e σ β : W)
    (he : extAccOf (Exterior.extWSOf x1W asmW bodyW) x e=true)
    (hσ : σ.length=3*(BinarySource.compileSource src).triples)
    (hT : SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target)
    (hβ : β.length=(BinarySource.compileSource src).triples)
    (hw : MaskAdapter.check (mesh x) (fwd mesh x e σ β)=true)
    (q : Nat → Triangle Rat) (hg : MaskGlued (mesh x) (fwd mesh x e σ β) q)
    (hd : ∀ f, f<(mesh x).faces.length → Develops (q f) (faceAt (mesh x) f).triangle)
    (hpd : PairwiseDisjoint (mesh x).faces.length q) :
    ∀ l, Ext.asmData (srcN x) e=some l → ∀ d, d∈l → ∀ i j, i<d.1.length → j<d.1.length → i≠j →
      ContactGlued (q (d.1.getD i 0)) (q (d.1.getD j 0))
        (fun c => meshGlueB (mesh x) (fwd mesh x e σ β) (d.1.getD i 0) (d.1.getD j 0) c.val) := by
  intro l hl d hdl
  rw [Exterior.extAccOf_strong_eq x1W asmW bodyW hasm, Bool.and_eq_true] at he
  obtain ⟨hweak, hngB⟩ := he
  rw [Ext.extWOf_asm_meaning x1 x1W asmW bodyW h1 hasm x src e hp, Bool.and_eq_true] at hweak
  obtain ⟨hdec, hacc⟩ := hweak
  unfold Ext.accP at hacc
  rw [hParse x src hp, Bool.and_eq_true] at hacc
  have hx2 := hacc.2
  simp only at hx2
  rw [Ext.x2_eq_asm, hl] at hx2
  simp only [List.all_eq_true] at hx2
  unfold Exterior.ngB Exterior.ng at hngB
  rw [hParse x src hp] at hngB
  simp only [hl, List.all_eq_true] at hngB
  obtain ⟨hnd, hA, hvm⟩ := hM x src hp e σ β hdec hσ hT hβ hw l hl d hdl
  exact Class1.class1_contact (mesh x) _ d.1 d.2 hw (hx2 d hdl) (hngB d hdl) hnd hA hvm q hg hd hpd

end ConvexUnfolding.SectionI.Strong.StrongForward
