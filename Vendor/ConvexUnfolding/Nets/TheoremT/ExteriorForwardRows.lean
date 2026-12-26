module

public import ConvexUnfolding.Nets.TheoremT.ExteriorActualRows
public import ConvexUnfolding.Nets.TheoremT.ExteriorForwardOwners
public import ConvexUnfolding.Nets.Labels.ForwardRoute

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual row bounds for the constructed forward mask

The good blocks recover the selected owner word directly from the satisfying
bit string. Its literal owner-zero load is the source target.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.SourceMassBounds ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.CountingSimplePadding ConvexUnfolding.SectionG.DoubletClassification

noncomputable section

theorem selector_owner_zero (σ : List Bool) :
    Capped.ownerMask σ.length (CountingPadding.owners σ) 0=σ := by
  unfold Capped.ownerMask Capped.sources
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map,List.getElem_range,Function.comp_apply,ownM,
    show ¬285+i<285 by omega,ite_false,show 285+i-285=i by omega]
  rw [owners_getD σ i hi',List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
  cases σ[i] <;> rfl

theorem forward_mask_parts (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : ConvexUnfolding.SectionJ.Fib.DecodedForward x src e σ β) :
    let N := srcN x
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    let S := srcPart (3*N) (srcPos N) m
    extPart 2697 (extPos N) m=e ∧ PatchTree N S ∧ ThreeRootCut N S ∧
      IsOwnerWord N S (CountingPadding.owners σ) ∧
      (∀ z, Capped.src N z → ownM (CountingPadding.owners σ) z≠2) ∧
      Capped.ownerMask N (CountingPadding.owners σ) 0=σ := by
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hf
  have hN := srcN_of_parse hx
  have hσN : σ.length=srcN x := hσl.trans hN.symm
  obtain ⟨hw,_⟩ := compiled_facts hx
  obtain ⟨ss,hss,hσ⟩ := padded_representation hx σ (hσl.trans hw.symm) hσt
  have hrec : recover σ=ss := by rw [hσ,recover_liftBits]
  have hbs : β.length=ss.length := hβ.trans hss.symm
  have en : srcN x=3*ss.length := by rw [hN,hss]
  have hp := srcWord_patchTree ss β hbs
  have hlen : (srcWord ss β).length=3*(3*ss.length) := by rw [srcWord_length ss β hbs]; omega
  have h3 := (source_patch_duality _ _ hlen).mp hp
  have hl : LabelPartition (Labels.mesh x).edges.length 2697 (3*srcN x)
      (extPos (srcN x)) (srcPos (srcN x)) (posLabel (srcN x)) := by
    rw [(Labels.body_valid x src hx).2.2]
    exact label_partition _
  have hel : e.length=2697 := by
    apply Classical.byContradiction
    intro hn
    rw [Ext.decode_length _ _ hn] at hd
    exact Bool.false_ne_true hd
  have hgext := extPart_glue hl e (srcWord (recover σ) β) hel
  have hgsrc := srcPart_glue hl e (srcWord (recover σ) β) (by rw [hrec,en]; exact hlen)
  dsimp only
  refine ⟨hgext,?_⟩
  change srcPart (3*srcN x) (srcPos (srcN x)) (FwdC.fwd (Labels.mesh x) x e σ β)=
    srcWord (recover σ) β at hgsrc
  rw [hgsrc,hrec]
  refine ⟨en.symm ▸ hp,en.symm ▸ h3,?_,?_,?_⟩
  · rw [en,hσ]
    exact forward_owner_word ss β hbs
  · intro z hz
    have hi : z-285<σ.length := by unfold Capped.src at hz; omega
    unfold ownM
    rw [if_neg (by unfold Capped.src at hz; omega),owners_getD σ _ hi]
    cases σ.getD (z-285) false <;> decide
  · rw [← hσN]
    exact selector_owner_zero σ

theorem forward_row_error (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : ConvexUnfolding.SectionJ.Fib.DecodedForward x src e σ β)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hq : let m := FwdC.fwd (Labels.mesh x) x e σ β
      ConvexUnfolding.SectionJ.Fib.RefTreeGeometry (Labels.recordInput x m) (Labels.recordPoint x o m) q)
    (hU : let m := FwdC.fwd (Labels.mesh x) x e σ β
      let I := Labels.recordInput x m
      FirstOrderField I.length (DeterministicTreeChecker.parent I)
        (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) q (Labels.recordHeight x o m) U) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    ∃ ordS ordE : Nat → Order,
      (∀ f, f≤2*srcN x → ∀ k : Fin 3,
        Labels.recordLabel x m (Labels.faceInTree x m f) ((ordS f).index k)=
          SourceFlat.label (srcN x) f k) ∧ ExteriorOrderLabels x m ordE ∧
      let s := SourceFlat.face (srcN x) (refP o) 0
      let t := permute (ordS 0) (q (Labels.faceInTree x m 0))
      let Z := exteriorFrameField s t x m ordE U
      ∀ f g r, IsRow (refP o) (srcN x) e f g r →
        Bounded (fieldRow Z f g r-rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r)
          (1984*massBudget (srcT x) (compressionBits (coeffHeight x))) := by
  obtain ⟨he,hpatch,hcut,hown,hno2,hom⟩ := forward_mask_parts x src e σ β hf
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hf
  have hr := Labels.forward_route x src hx e σ β hd hσl hσt hβ
  obtain ⟨hcomp,htar,_⟩ := Con.source_link x src hx _ _ o href
  have hload : SATWeights.choose o.compiled.weights (Capped.ownerMask (srcN x)
      (CountingPadding.owners σ) 0)=srcT x := by
    rw [hom,← htar,hcomp]
    exact hσt
  exact actual_row_error x src hx _ hr o href q hq U hU hpatch (CountingPadding.owners σ)
    hcut hown hno2 hload e he hd

#print axioms forward_mask_parts
#print axioms forward_row_error
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
