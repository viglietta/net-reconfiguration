module

public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Nets.Fibers.FiberReduction
public import ConvexUnfolding.Nets.Exterior.ExtAcceptance
public import ConvexUnfolding.Development.MaskAdapterCorrectness
public import ConvexUnfolding.Nets.TheoremT.Overlap

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Forward masks: spanning-tree half and the geometric semantics of `check` on CON's body

Write `meshCon H x := meshOf (Con.bodyData H x)` and `fwd x e σ β` for the forward mask
`F(σ, β, e) = glue nE posLabel e (srcWord (recover σ) β)` of AMB §2.

Proved (only `propext`, `Classical.choice`, `Quot.sound`), for every coefficient height `H`
under VAL's `TheoremVSpec (Con.bodyData H)`:
* `realises_con`: the CON mesh realises `layoutOf x` (CANB's `realises_of_faces` with the face
  renumbering of `check_spec_con`, restated so that it can be used outside CANB's proof);
* `check_con_iff`: `MaskAdapter.check (meshCon H x) m = true` iff the mask is a dual spanning
  tree (`FullTree`) and the ordinary geometric semantics `MaskAdapter.Geometric` holds over `ℚ`
  (some glued, congruent, pairwise interior-disjoint planar placement of the faces);
* `forward_fullTree`: every forward mask of a decoded exterior is a dual spanning tree
;
* `forward_check_iff`: for a decoded exterior, `check` of the forward mask iff `Geometric`;
* `ubForward_of_geometric`: **`UbForwardSpec` from `GeomForwardSpec`** (the forward mask of an
  accepted exterior has a pairwise disjoint development) and `ExtDecodes`;
* `geometric_of_unfolding`: `Geometric` from a `MaskUnfolding` with pairwise disjoint faces.

U(b); see `ConvexUnfolding.Nets.Fibers.FwdUb`). The global geometric
NP/#P classification is **not** proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdC

open Complexity
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.CanB

/-- The CON mesh at coefficient height `H`. -/
abbrev meshCon (H : W → Nat) (x : W) : MaskAdapter.Mesh := meshOf (Con.bodyData H x)

/-- The forward mask `F(σ, β, e)` on the labels of the mesh `msh`. -/
abbrev fwd (msh : MaskAdapter.Mesh) (x e σ β : W) : W :=
  glue msh.edges.length (layoutOf x).posLabel e (srcWord (recover σ) β)

theorem realises_con (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) : RealisesLayout (meshCon H x) (srcN x) (layoutOf x) := by
  have hs := (hV x src hx).2.1
  have hN : 1≤srcN x := by rw [srcN_of_parse hx]; exact ExteriorCount.nSrc_pos x src hx
  cases hmd : BinaryTarget.meshFromData (Con.bodyData H x) with
  | none => rw [hmd] at hs; simp at hs
  | some msh =>
    have e : meshOf (Con.bodyData H x)=msh := by simp [meshOf, hmd]
    show RealisesLayout (meshOf (Con.bodyData H x)) (srcN x) (layoutOf x)
    rw [e]
    obtain ⟨hhull,_,_,_⟩ := HullEdgeIncidence.meshFromData_decomposition _ msh hmd
    exact realises_of_faces _ msh hmd _ hN (facesRealise_of_perm _ _
      (HullFacetUniqueness.hullFacets_nodup _ _ hhull) (faceLabels_bodyData_perm H x src hx))

theorem meshValid_con (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) : MaskAdapter.MeshValid (meshCon H x) := by
  have hs := (hV x src hx).2.1
  cases hmd : BinaryTarget.meshFromData (Con.bodyData H x) with
  | none => rw [hmd] at hs; simp at hs
  | some msh =>
    have e : meshOf (Con.bodyData H x)=msh := by simp [meshOf, hmd]
    show MaskAdapter.MeshValid (meshOf (Con.bodyData H x))
    rw [e]
    exact BinaryTarget.meshFromData_valid _ _ hmd

/-- **`check` on CON's body = dual spanning tree + geometric semantics over `ℚ`.** -/
theorem check_con_iff (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (m : W) (hm : m.length=(meshCon H x).edges.length) :
    MaskAdapter.check (meshCon H x) m=true ↔
      FullTree (srcN x) (layoutOf x).nQ (layoutOf x).nX (layoutOf x).extEnds
        (extPart (layoutOf x).nX (layoutOf x).extPos m) (srcPart (3*srcN x) (layoutOf x).srcPos m) ∧
      MaskAdapter.Geometric (K:=Rat) (meshCon H x) m := by
  have hval := meshValid_con H hV x src hx
  have hL : LabelPartition (layoutOf x).nE (layoutOf x).nX (3*srcN x) (layoutOf x).extPos
      (layoutOf x).srcPos (layoutOf x).posLabel := ExteriorMesh.label_partition (srcN x)
  rw [MaskAdapter.check_correct (K:=Rat), ← MaskAdapter.checkRoute_correct,
    checkRoute_iff_fullTree (meshCon H x) (srcN x) (layoutOf x) hval hL (realises_con H hV x src hx) m hm]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hval, h.1, h.2⟩⟩

/-- **Forward masks of decoded exteriors are dual spanning trees** (AMB Lemmas 3.6, 3.7). -/
theorem forward_fullTree (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x=some src) (e σ β : W) (hd : ExteriorDecode.decode (srcN x) e=true)
    (hσl : σ.length=3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target)
    (hβ : β.length=(BinarySource.compileSource src).triples) :
    FullTree (srcN x) (layoutOf x).nQ (layoutOf x).nX (layoutOf x).extEnds
      (extPart (layoutOf x).nX (layoutOf x).extPos (fwd (meshCon H x) x e σ β))
      (srcPart (3*srcN x) (layoutOf x).srcPos (fwd (meshCon H x) x e σ β)) := by
  obtain ⟨hwl,_⟩ := compiled_facts hp
  have hN1 : 1≤3*(BinarySource.compileSource src).triples := ExteriorCount.nSrc_pos x src hp
  have en := srcN_of_parse hp
  have hel : e.length=Kext := by
    refine Classical.byContradiction fun hne => ?_
    rw [Ext.decode_length _ _ hne] at hd; exact absurd hd (by simp)
  have hFr : FrameIncidence (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext
      (layoutOf x).extEnds (layoutOf x).port (layoutOf x).portOuter := by
    simp only [layoutOf,ExteriorCount.layout,Kext,en]
    exact ExteriorMesh.frame_incidence _ hN1
  have hLab : LabelPartition (meshCon H x).edges.length Kext (3*(3*(BinarySource.compileSource src).triples))
      (layoutOf x).extPos (layoutOf x).srcPos (layoutOf x).posLabel := by
    rw [(hV x src hp).2.2]
    simp only [layoutOf,ExteriorCount.layout,Kext,en]
    exact ExteriorMesh.label_partition _
  have hDF : DecodedForest (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext
      (layoutOf x).extEnds (layoutOf x).port (layoutOf x).portOuter e := by
    have hd' := hd
    simp only [layoutOf,ExteriorCount.layout,Kext,en] at hd' ⊢
    exact ExteriorDecode.decode_sound _ hN1 _ hd'
  obtain ⟨ss,hss,hσ⟩ := padded_representation hp σ (by rw [hσl,hwl]) hσT
  have hrec : recover σ=ss := by rw [hσ,recover_liftBits]
  have hsw : (srcWord (recover σ) β).length=3*(3*(BinarySource.compileSource src).triples) := by
    rw [hrec, srcWord_length ss β (by rw [hβ,hss]), hss]; omega
  have hext := extPart_glue hLab e (srcWord (recover σ) β) hel
  have hsrc := srcPart_glue hLab e (srcWord (recover σ) β) hsw
  have hnX : (layoutOf x).nX=Kext := by simp [layoutOf,ExteriorCount.layout,Kext]
  rw [hnX, en]
  show FullTree (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext (layoutOf x).extEnds
      (extPart Kext (layoutOf x).extPos (glue (meshCon H x).edges.length (layoutOf x).posLabel e
        (srcWord (recover σ) β)))
      (srcPart (3*(3*(BinarySource.compileSource src).triples)) (layoutOf x).srcPos
        (glue (meshCon H x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β)))
  rw [hext, hsrc]
  have hsl : (srcWord (recover σ) β).length=3*(3*(BinarySource.compileSource src).triples) := hsw
  refine (gluing hN1 hFr hDF hsl).mpr ?_
  rw [hrec]
  have := srcWord_patchTree ss β (by rw [hβ,hss])
  rwa [hss] at this

theorem fwd_length (H : W → Nat) (x e σ β : W) :
    (fwd (meshCon H x) x e σ β).length=(meshCon H x).edges.length := by simp [glue]

/-- **For a decoded exterior, the forward mask is accepted iff it has a disjoint development.** -/
theorem forward_check_iff (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x=some src) (e σ β : W) (hd : ExteriorDecode.decode (srcN x) e=true)
    (hσl : σ.length=3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target)
    (hβ : β.length=(BinarySource.compileSource src).triples) :
    MaskAdapter.check (meshCon H x) (fwd (meshCon H x) x e σ β)=true ↔
      MaskAdapter.Geometric (K:=Rat) (meshCon H x) (fwd (meshCon H x) x e σ β) := by
  rw [check_con_iff H hV x src hp _ (fwd_length H x e σ β)]
  exact ⟨fun h => h.2, fun h => ⟨forward_fullTree H hV x src hp e σ β hd hσl hσT hβ, h⟩⟩

/-- `Geometric` from a mask unfolding whose faces are pairwise interior-disjoint. -/
theorem geometric_of_unfolding (m : MaskAdapter.Mesh) (mask : List Bool)
    (X : Nat → TriangleSemantics.Triangle Rat) (hu : TheoremT.MaskUnfolding m mask X)
    (hd : RationalTreeDevelopment.PairwiseDisjoint m.faces.length X) :
    MaskAdapter.Geometric (K:=Rat) m mask :=
  ⟨X, hu.1, hu.2.1, hd⟩

/-- **Prop. U(b), development form:** the forward mask of an accepted exterior has a glued,
congruent, pairwise interior-disjoint planar placement. -/
def GeomForwardSpec (H : W → Nat) (extW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extW x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    MaskAdapter.Geometric (K:=Rat) (meshCon H x) (fwd (meshCon H x) x e σ β)

/-- **`UbForwardSpec` from its development form.** -/
theorem ubForward_of_geometric (H : W → Nat) (extW : W → W) (hV : TheoremVSpec (Con.bodyData H))
    (hED : ExtDecodes extW) (hG : GeomForwardSpec H extW) :
    Fib.UbForwardSpec (meshCon H) extW := by
  intro x src hp e σ β he hσl hσT hβ
  exact (forward_check_iff H hV x src hp e σ β (hED x src hp e he) hσl hσT hβ).mpr
    (hG x src hp e σ β he hσl hσT hβ)

end ConvexUnfolding.SectionI.Fib.FwdC
