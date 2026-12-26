module

public import ConvexUnfolding.Nets.Body.Interface
public import ConvexUnfolding.Nets.Body.Defs

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The fiber hypotheses `hUa`, `hUb` reduced to the prose propositions

The interface specifications `Interface.UaSpec` and `Interface.UbSpec` quantify over *every*
accepted mask, respectively over every accepted exterior word. The prose
(the design notes, as repaired)
proves them in two layers: a combinatorial layer and the
geometric propositions

* **Proposition 4.6** (Lemmas 4.1, 4.2, 4.5; uses V, H1, H2'(a2)): the exterior part of an
  accepted mask passes `decode` — here `DecodedSpec`;
* **Proposition U(a)** (uses V, T' case 1): if `e` is decoded, `σ` a padded solution, `β`
  routing bits and the forward mask `F(σ,β,e)` is accepted, then `e` is accepted — here
  `UaForwardSpec`;
* **Proposition U(b)** (uses V, T', R1): if `e` is accepted then `F(σ,β,e)` is accepted —
  here `UbForwardSpec`;
* **H2'(a1), H2'(b)** (Lemmas 4.4, 4.8 with FHT Theorem H2): exactly `Interface.H2aSpec`,
  `Interface.H2bSpec` (no further reduction is made here).

What is proved here (every statement compiles with only `propext`, `Classical.choice`,
`Quot.sound`):

* `ua_of_parts`: for **any** mesh function with `2697 + 3N` edges, `CheckSpec`,
  `DecodedSpec`, `H2aSpec`, `H2bSpec` and `UaForwardSpec` imply `UaSpec`. This is the
  inverse direction of Theorem C (Lemma 4.8, Corollary 4.7, Lemma 3.6 and the gluing
  Lemma 3.7): an accepted mask *is* a forward mask `F(σ,β,e)` with `e` decoded, so U(a) need
  only be proved for forward masks (T' case 1), as the prose says.
* `ub_of_forward`: `CheckSpec` and `UbForwardSpec` imply `UbSpec`.
* `fib_of_parts`, `fib_con`: the four FIB specifications from the parts, for any mesh and
  for the CON mesh `fun x => meshOf (Con.bodyData H x)` at any coefficient height `H`
  (with VAL's `TheoremVSpec` supplying the edge count).

What is **not** proved: `DecodedSpec`, `UaForwardSpec`, `UbForwardSpec`, `H2aSpec`,
`H2bSpec` themselves — they are geometric (V, H1, H2, T, R1) and remain explicit hypotheses.
`geo` and `extW` are parameters (CANB's `geo` and EXT's `extWOf Reg.bodyW` are not frozen).
The global geometric NP/#P classification is **not** proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib

open Complexity
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Interface

/-! ## The prose propositions as specifications -/

/-- The mesh has the `2697 + 3N` edges of Theorem V (a conclusion of `TheoremVSpec`). -/
def EdgeCountSpec (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → (mesh x).edges.length=Kext+3*srcN x

/-- **Proposition 4.6** (Lemmas 4.1, 4.2, 4.5; V, H1, H2'(a2)): the exterior part of an
accepted mask is a decoded exterior state. -/
def DecodedSpec (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
    MaskAdapter.check (mesh x) m=true →
    ExteriorDecode.decode (srcN x) (extPart Kext (layoutOf x).extPos m)=true

/-- **Proposition U(a)** (V, T' case 1), on forward masks only: a decoded exterior whose
forward mask `F(σ,β,e)` is accepted is an accepted exterior. -/
def UaForwardSpec (mesh : W → MaskAdapter.Mesh) (extW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W,
    ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    MaskAdapter.check (mesh x) (glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β))=true →
    extAccOf extW x e=true

/-- **Proposition U(b)** (V, T', R1): the forward mask of an accepted exterior, a padded
solution and routing bits is accepted. -/
def UbForwardSpec (mesh : W → MaskAdapter.Mesh) (extW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extW x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    MaskAdapter.check (mesh x) (glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β))=true

/-! ## Reductions -/

/-- **`hUa` from Proposition 4.6, H2'(a1), H2'(b) and Proposition U(a) on forward masks.**
An accepted mask is the forward mask of its own exterior part, the selector of its owner
word and its routing bits (Lemmas 3.5–3.7, 4.8 and Corollary 4.7, via the classification); U(a) then applies. -/
theorem ua_of_parts (mesh : W → MaskAdapter.Mesh) (extW : W → W) (geo : W → W → Bool)
    (hEdges : EdgeCountSpec mesh) (hCheck : CheckSpec mesh geo) (hDec : DecodedSpec mesh)
    (hH2a : H2aSpec mesh) (hH2b : H2bSpec mesh) (hUaF : UaForwardSpec mesh extW) :
    UaSpec mesh extW := by
  intro x src hp m hm hc
  obtain ⟨hwl,hsum⟩ := compiled_facts hp
  have hN1 : 1≤3*(BinarySource.compileSource src).triples := ExteriorCount.nSrc_pos x src hp
  have en := srcN_of_parse hp
  have hFr : FrameIncidence (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext
      (layoutOf x).extEnds (layoutOf x).port (layoutOf x).portOuter := by
    simp only [layoutOf,ExteriorCount.layout,Kext,en]
    exact ExteriorMesh.frame_incidence _ hN1
  have hLab : LabelPartition (mesh x).edges.length Kext (3*(3*(BinarySource.compileSource src).triples))
      (layoutOf x).extPos (layoutOf x).srcPos (layoutOf x).posLabel := by
    rw [hEdges x src hp]
    simp only [layoutOf,ExteriorCount.layout,Kext,en]
    exact ExteriorMesh.label_partition _
  have hd0 := hDec x src hp m hm hc
  have hDF : DecodedForest (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext
      (layoutOf x).extEnds (layoutOf x).port (layoutOf x).portOuter (extPart Kext (layoutOf x).extPos m) := by
    have hd := hd0
    simp only [layoutOf,ExteriorCount.layout,Kext,en] at hd ⊢
    exact ExteriorDecode.decode_sound _ hN1 _ hd
  obtain ⟨hft,_⟩ := (hCheck x src hp m hm).mp hc
  have hsl : (srcOf src (layoutOf x) m).length=3*(3*(BinarySource.compileSource src).triples) := by
    simp [srcPart]
  have hpt := (gluing hN1 hFr hDF hsl).mp hft
  have h3 := (source_patch_duality _ _ hsl).mp hpt
  obtain ⟨o,ho⟩ := ownerWord_exists h3
  obtain ⟨hl0,hl1,hno2⟩ := hH2a x src hp m hm hc o ho
  have hmem := mem_of_getD ho.1 (fun i hi => ⟨(ho.2 i hi).1,hno2 i hi⟩)
  have hσl : (selector o).length=3*(BinarySource.compileSource src).triples := by
    simp [selector,ho.1]
  have hsplit := choose_split (BinarySource.compileSource src).weights (selector o) (by rw [hσl,hwl])
  rw [←selector_owner_one o hmem,hsum] at hsplit
  have hT : SATWeights.choose (BinarySource.compileSource src).weights (selector o)=
      (BinarySource.compileSource src).target := by
    unfold selector at hsplit ⊢; omega
  obtain ⟨ss,hss,hσ⟩ := padded_representation hp (selector o) (by rw [hσl,hwl]) hT
  have hown : IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m)
      (CountingPadding.owners (liftBits ss)) := by
    rw [←hσ,owners_selector o hmem]; exact ho
  have hcls := lifted_cut_classification ss (srcOf src (layoutOf x) m) (by rw [hsl,hss]; omega)
    (by rw [hss]; exact h3) (by rw [hss]; exact hown)
    (by rw [hss]; exact hH2b x src hp m hm hc ss hss hown)
  have hm' := glue_parts hLab m hm
  refine hUaF x src hp _ (selector o) (betaOf (BinarySource.compileSource src).triples (srcOf src (layoutOf x) m))
    hd0 hσl hT (betaOf_length _ _) ?_
  rw [hσ,recover_liftBits]
  rw [hss] at hcls
  have hsrc : srcPart (3*(3*(BinarySource.compileSource src).triples)) (layoutOf x).srcPos m =
      srcWord ss (betaOf (BinarySource.compileSource src).triples (srcOf src (layoutOf x) m)) := hcls
  rw [← hsrc, hm']
  exact hc

/-- **`hUb` from Proposition U(b)**: the non-overlap half of an accepted mask. -/
theorem ub_of_forward (mesh : W → MaskAdapter.Mesh) (extW : W → W) (geo : W → W → Bool)
    (hCheck : CheckSpec mesh geo) (hUbF : UbForwardSpec mesh extW) : UbSpec mesh extW geo := by
  intro x src hp e σ β he hσl hσT hβ
  have hc := hUbF x src hp e σ β he hσl hσT hβ
  exact ((hCheck x src hp _ (by simp [glue])).mp hc).2

/-- The four FIB specifications from the prose propositions, for any mesh function. -/
theorem fib_of_parts (mesh : W → MaskAdapter.Mesh) (extW : W → W) (geo : W → W → Bool)
    (hEdges : EdgeCountSpec mesh) (hCheck : CheckSpec mesh geo) (hDec : DecodedSpec mesh)
    (hH2a : H2aSpec mesh) (hH2b : H2bSpec mesh) (hUaF : UaForwardSpec mesh extW)
    (hUbF : UbForwardSpec mesh extW) :
    UaSpec mesh extW ∧ H2aSpec mesh ∧ H2bSpec mesh ∧ UbSpec mesh extW geo :=
  ⟨ua_of_parts mesh extW geo hEdges hCheck hDec hH2a hH2b hUaF, hH2a, hH2b,
    ub_of_forward mesh extW geo hCheck hUbF⟩

/-- Theorem V gives the edge count. -/
theorem edgeCount_of_theoremV (bodyData : W → BinaryTarget.Data) (hV : TheoremVSpec bodyData) :
    EdgeCountSpec (fun x => meshOf (bodyData x)) :=
  fun x src hp => (hV x src hp).2.2

/-- **Instantiation against CON** (`ConvexUnfolding.Nets.Body.Defs`): for every coefficient height `H`, the
mesh `fun x => meshOf (Con.bodyData H x)` of the frozen constructor, VAL's Theorem V and
the prose propositions give the four FIB specifications in exactly the form consumed by
`Interface.reduction_from_contract` (with `H := Ext.coeffHeight`, `extW := Ext.extWOf Reg.bodyW`,
`geo := CanB.geo` once those exist). -/
theorem fib_con (H : W → Nat) (extW : W → W) (geo : W → W → Bool)
    (hV : TheoremVSpec (Con.bodyData H))
    (hCheck : CheckSpec (fun x => meshOf (Con.bodyData H x)) geo)
    (hDec : DecodedSpec (fun x => meshOf (Con.bodyData H x)))
    (hH2a : H2aSpec (fun x => meshOf (Con.bodyData H x)))
    (hH2b : H2bSpec (fun x => meshOf (Con.bodyData H x)))
    (hUaF : UaForwardSpec (fun x => meshOf (Con.bodyData H x)) extW)
    (hUbF : UbForwardSpec (fun x => meshOf (Con.bodyData H x)) extW) :
    UaSpec (fun x => meshOf (Con.bodyData H x)) extW ∧
    H2aSpec (fun x => meshOf (Con.bodyData H x)) ∧
    H2bSpec (fun x => meshOf (Con.bodyData H x)) ∧
    UbSpec (fun x => meshOf (Con.bodyData H x)) extW geo :=
  fib_of_parts _ extW geo (edgeCount_of_theoremV _ hV) hCheck hDec hH2a hH2b hUaF hUbF

end ConvexUnfolding.SectionI.Fib
