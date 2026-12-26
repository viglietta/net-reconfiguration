module

public import ConvexUnfolding.Nets.Strong.StrongExterior
public import ConvexUnfolding.Nets.Strong.StrictCert
public import ConvexUnfolding.Nets.Fibers.FiberReduction
public import ConvexUnfolding.Nets.Canonical.CanonicalExt
public import ConvexUnfolding.Nets.PropW.X2Reduce

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The strong hypotheses `hUa⁺`, `hUb⁺`, Theorem B⁺ reduced to the weak specifications plus
# the strong-only statements; the assembled strong reduction

Module `ConvexUnfolding.Nets.Strong.StrongHypotheses`,
namespace `ConvexUnfolding.SectionI.Strong.Hyp`.

Throughout, `extW := Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW` is EXT's registered weak exterior
decider and `extWS := Exterior.extWSOf x1W asmW bodyW` the registered strong one
(`extAccOf extWS = extAccOf extW && NG`, `Exterior.extAccOf_strong_eq`), both under EXT's
hypothesis `hasm` on `asmW`.

**hUa⁺** (the design notes Proposition 3.5(a)):

* `ua_of_parts_gen`: FIB's `ua_of_parts` generic in the mask check `chk` (any check that implies
  the weak one): the weak `EdgeCountSpec`, `CheckSpec`, `DecodedSpec`, `H2aSpec`, `H2bSpec`
  and U(a) on forward masks *for `chk`* give `UaSpecG chk`;
* `NGForwardSpec` (**strong-only**, prose Lemma 3.2 "only if"): a decoded `e` whose forward mask
  `F(σ,β,e)` is *strongly* accepted passes NG;
* **`uaS_of_parts`**: weak `EdgeCountSpec`, `CheckSpec`, `DecodedSpec`, `H2aSpec`, `H2bSpec`,
  weak `UaForwardSpec mesh extW`, and `NGForwardSpec` give
  `UaSpecG StrongTarget.check mesh extWS` (= `hUa⁺`).

**hUb⁺** (Proposition 3.5(b)):

* `StrongForwardSpec` (**strong-only**): the forward mask of an `extWS`-accepted exterior passes
  the closed-contact scan `checkStrong` of the full mesh;
* `StrongForwardCertSpec` (the same, in certificate form = prose Lemma 3.2 "if" + Lemmas
  3.3–3.4 + fans): the forward mask has a rational development in the original numbering with
  the retained edges glued and, for every ordered pair of faces, a `StrictCert.GlueCert`
  (comparisons `≥ 0`, every zero comparison an identity with a union-find-identified corner;
  strict certificates are the special case `glueCert_of_strict`);
  `strongForward_of_certs : DecodedSpec … → CheckSpec … → UbForwardSpec … → StrongForwardCertSpec → StrongForwardSpec`;
* **`ubS_of_forward`**: weak `CheckSpec`, weak `UbForwardSpec mesh extW`, and `StrongForwardSpec`
  give `UbSpec mesh extWS (geoPlus mesh geo)` (= `hUb⁺`).

**Theorem B⁺** (§4):

* `WStrongGeom m N e part` (**the extra strong obligation**, replacing W's `WGeom`): a rational
  development of the view mesh with the retained hinges glued, the physical metrics, an
  injective normalisation, and for every ordered pair of view faces a `GlueCert` with the
  union-find glue mask of the view. Compared with W's `geometric_of_separated` input (one weakly
  separating line per pair) the only additional requirement is the third clause of
  `GlueCert`: **every corner of the second face lying on the separating line coincides with
  a corner of the first face identified with it through the assembly's retained hinges**.
  For W's route (the design notes, `Robust`) this means: box/strict-axis/uniformly separated
  pairs (strict margin) are unchanged; the non-identified touching pairs need their first-order
  rows at *every non-identified* common corner (prose (B⁺2)–(B⁺3)); the identified pairs need
  zeros only at identified corners.
* `wgeom_of_strong : WStrongGeom → WGeom` (the strong obligation implies W's);
* `x2Plus_of_obligations`: `WComb` and, for every part, `WValid ∧ WStrongGeom` give `x2Plus = true`;
* `propWPlus_of_obligations`: the same at the canonical exterior `CanB.e0` for CON's body;
* **`canonical_extWS`**: `CanonicalSpec extWS` (Theorem B⁺) from `hasm`, `h1`, `hParse`,
  `decode 1 e0`, Proposition C (`x1 x e0`) and X2⁺ at `e0` — CANB's `canonical_of_x1x2`
  with `x2 := x2Plus`; `theoremBPlus_of_obligations` with X2⁺ from the W⁺ obligations.

**Assembly:** `strong_reduction_from_parts`: SL's `strong_reduction_from_contract` with
`extWS := extWSOf x1W asmW bodyW`, `PolyTime`, `ExtDecodes`, B⁺, `hUa⁺`, `hUb⁺` all supplied
by the theorems above, leaving exactly: the weak contract items, EXT's parameters
(`x1W`, `asmW` with their specs and `PolyTime`), FIB's five weak specs, CANB's `hDec`, `hX1`, and
the strong-only `NGForwardSpec`, `StrongForwardSpec`, and X2⁺ at `e0`.

Nothing here proves any of the remaining geometric statements. The global geometric NP/#P
classification is **not** proved.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Strong.Hyp

open Complexity
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib (EdgeCountSpec DecodedSpec UaForwardSpec UbForwardSpec)
open ConvexUnfolding.SectionI.Strong.GenericReduction (UaSpecG geoPlus strong_reduction_from_contract)
open ConvexUnfolding.SectionI.Strong.Exterior
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong.StrictCert (GlueCert strong_check_of_certs glueCert_weak)

/-! ## hUa⁺ -/

/-- U(a) on forward masks, for an arbitrary mask check. -/
def UaForwardSpecG (chk : MaskAdapter.Mesh → W → Bool) (mesh : W → MaskAdapter.Mesh) (extW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W,
    ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    chk (mesh x) (glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β))=true →
    extAccOf extW x e=true

/-- **FIB's `ua_of_parts`, generic in the check.** The inverse direction of Theorem C uses only
the weak check, which every admissible `chk` implies. -/
theorem ua_of_parts_gen (chk : MaskAdapter.Mesh → W → Bool)
    (hmono : ∀ m mask, chk m mask=true → MaskAdapter.check m mask=true)
    (mesh : W → MaskAdapter.Mesh) (extW : W → W) (geo : W → W → Bool)
    (hEdges : EdgeCountSpec mesh) (hCheck : CheckSpec mesh geo) (hDec : DecodedSpec mesh)
    (hH2a : H2aSpec mesh) (hH2b : H2bSpec mesh) (hUaF : UaForwardSpecG chk mesh extW) :
    UaSpecG chk mesh extW := by
  intro x src hp m hm hcs
  have hc := hmono _ _ hcs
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
  exact hcs

/-- **Strong-only statement for `hUa⁺`** (prose Lemma 3.2, "only if"; uses Lemma 1.12): a
decoded exterior whose forward mask is strongly accepted passes NG on the parsed body. -/
def NGForwardSpec (mesh : W → MaskAdapter.Mesh) (bodyW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W,
    ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    StrongTarget.check (mesh x) (glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β))=true →
    ngB bodyW x e=true

/-- Strong U(a) on forward masks from the weak U(a) and the strong-only NG statement. -/
theorem uaForwardS (mesh : W → MaskAdapter.Mesh) (x1W asmW bodyW : W → W)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hUaF : UaForwardSpec mesh (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hNG : NGForwardSpec mesh bodyW) :
    UaForwardSpecG StrongTarget.check mesh (extWSOf x1W asmW bodyW) := by
  intro x src hp e σ β hd hσ hT hβ hc
  rw [extAccOf_strong_eq x1W asmW bodyW hasm, Bool.and_eq_true]
  exact ⟨hUaF x src hp e σ β hd hσ hT hβ (StrongTarget.check_weak _ _ hc), hNG x src hp e σ β hd hσ hT hβ hc⟩

/-- **`hUa⁺` from the weak specifications and the strong-only NG statement.** -/
theorem uaS_of_parts (mesh : W → MaskAdapter.Mesh) (x1W asmW bodyW : W → W) (geo : W → W → Bool)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hEdges : EdgeCountSpec mesh) (hCheck : CheckSpec mesh geo) (hDec : DecodedSpec mesh)
    (hH2a : H2aSpec mesh) (hH2b : H2bSpec mesh)
    (hUaF : UaForwardSpec mesh (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hNG : NGForwardSpec mesh bodyW) :
    UaSpecG StrongTarget.check mesh (extWSOf x1W asmW bodyW) :=
  ua_of_parts_gen StrongTarget.check StrongTarget.check_weak mesh _ geo hEdges hCheck hDec hH2a hH2b
    (uaForwardS mesh x1W asmW bodyW hasm hUaF hNG)

/-! ## hUb⁺ -/

/-- **Strong-only statement for `hUb⁺`** (prose Proposition 3.5(b), strong part): the forward
mask of an `extWS`-accepted exterior passes the closed-contact scan of the full mesh. -/
def StrongForwardSpec (mesh : W → MaskAdapter.Mesh) (extWS : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extWS x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    StrongTreeChecker.checkStrong
      (MaskAdapter.records (mesh x) (MaskAdapter.traversal (mesh x)
        (glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β))))
      (DeterministicTreeChecker.candidate (MaskAdapter.records (mesh x) (MaskAdapter.traversal (mesh x)
        (glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β)))))=true

/-- Certificates for every ordered pair of distinct faces of a mesh under a mask
(original numbering, union-find glue mask): Lemma 3.2 "if" (class 1, via NG), Lemmas 3.3–3.4
(classes 2–3, strict certificates) and the fan pairs (zeros only at identified corners). -/
def PairCerts (m : MaskAdapter.Mesh) (mask : List Bool) : Prop :=
  ∃ (q : Nat → Triangle Rat) (f : Point Rat → Point Rat),
    MaskAdapter.MaskGlued m mask q ∧
    (∀ i, i<m.faces.length → Develops (q i) (MaskAdapter.faceAt m i).triangle) ∧
    PreservesCombinations f ∧ (∀ a b, f a=f b → a=b) ∧
    ∀ i j, i<m.faces.length → j<m.faces.length → i≠j →
      ∃ E o : Point Rat, E≠(0,0) ∧ Nondegenerate (mapTriangle f (q i)) ∧
        Nondegenerate (mapTriangle f (q j)) ∧
        GlueCert E o (mapTriangle f (q i)) (mapTriangle f (q j)) (fun c => MeshGlue.meshGlueB m mask i j c.val)

theorem strong_of_pairCerts (m : MaskAdapter.Mesh) (mask : List Bool) (hw : MaskAdapter.check m mask=true)
    (h : PairCerts m mask) : StrongTarget.check m mask=true := by
  obtain ⟨hm, hr, _⟩ := (MaskAdapter.check_correct (K:=Rat) m mask).mp hw
  obtain ⟨q, f, hg, hd, hf, hinj, hc⟩ := h
  exact strong_check_of_certs m mask hm hr q hg hd f hf hinj hc

/-- `StrongForwardSpec` in certificate form. -/
def StrongForwardCertSpec (mesh : W → MaskAdapter.Mesh) (extWS : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extWS x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    PairCerts (mesh x) (glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β))

/-- Certificates give the strong-only forward statement (the weak forward acceptance supplies
mesh validity and the route). -/
theorem strongForward_of_certs (mesh : W → MaskAdapter.Mesh) (x1W asmW bodyW : W → W)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hUbF : UbForwardSpec mesh (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hcert : StrongForwardCertSpec mesh (extWSOf x1W asmW bodyW)) :
    StrongForwardSpec mesh (extWSOf x1W asmW bodyW) := by
  intro x src hp e σ β he hσ hT hβ
  have hw := hUbF x src hp e σ β (extAccOf_strong_weak x1W asmW bodyW hasm x e he) hσ hT hβ
  have hs := strong_of_pairCerts _ _ hw (hcert x src hp e σ β he hσ hT hβ)
  rw [StrongTarget.check_eq, hw, Bool.true_and] at hs
  exact hs

/-- **`hUb⁺` from the weak specifications and the strong-only forward statement.** -/
theorem ubS_of_forward (mesh : W → MaskAdapter.Mesh) (x1W asmW bodyW : W → W) (geo : W → W → Bool)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hCheck : CheckSpec mesh geo)
    (hUbF : UbForwardSpec mesh (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hSF : StrongForwardSpec mesh (extWSOf x1W asmW bodyW)) :
    UbSpec mesh (extWSOf x1W asmW bodyW) (geoPlus mesh geo) := by
  intro x src hp e σ β he hσ hT hβ
  have hw := hUbF x src hp e σ β (extAccOf_strong_weak x1W asmW bodyW hasm x e he) hσ hT hβ
  have hg := ((hCheck x src hp _ (by simp [glue])).mp hw).2
  unfold geoPlus
  rw [hg, Bool.true_and]
  exact hSF x src hp e σ β he hσ hT hβ

/-! ## Theorem B⁺ -/

open ConvexUnfolding.SectionI.PropW (WComb WValid WGeom geometric_of_separated)

/-- **The strong analytic obligation of an assembly view** (replaces W's `WGeom`). -/
def WStrongGeom (m : MaskAdapter.Mesh) (N : Nat) (e : W) (part : List Nat) : Prop :=
  PairCerts (Ext.viewMesh m N (Ext.retainedPairs N e) part).1 (Ext.viewMesh m N (Ext.retainedPairs N e) part).2

/-- The strong obligation implies W's (one weakly separating line per pair). -/
theorem wgeom_of_strong (m : MaskAdapter.Mesh) (N : Nat) (e : W) (part : List Nat)
    (h : WStrongGeom m N e part) : WGeom m N e part := by
  obtain ⟨q, f, hg, hd, hf, _, hc⟩ := h
  refine geometric_of_separated _ _ q hg hd f hf ?_
  intro i j hi hj hij
  obtain ⟨E, o, hE, hni, hnj, hcert⟩ := hc i j hi hj hij
  obtain ⟨a1, a2, a3, b1, b2, b3⟩ := glueCert_weak E o _ _ _ hcert
  exact ⟨E, o, hE, hni, hnj, a1, a2, a3, b1, b2, b3⟩

theorem view_strong (m : MaskAdapter.Mesh) (N : Nat) (e : W) (part : List Nat)
    (hv : WValid m N e part) (hs : WStrongGeom m N e part) :
    StrongTarget.check (Ext.viewMesh m N (Ext.retainedPairs N e) part).1
      (Ext.viewMesh m N (Ext.retainedPairs N e) part).2=true := by
  obtain ⟨q, f, hg, hd, hf, hinj, hc⟩ := hs
  exact strong_check_of_certs _ _ hv.1 hv.2 q hg hd f hf hinj hc

/-- **X2⁺ from the strong obligations.** -/
theorem x2Plus_of_obligations (m : MaskAdapter.Mesh) (N : Nat) (e : W) (parts : List (List Nat))
    (hc : WComb N e parts)
    (hview : ∀ part, part ∈ parts → WValid m N e part ∧ WStrongGeom m N e part) :
    x2Plus m N e=true := by
  obtain ⟨hp, hl, h01, h2, h0⟩ := hc
  unfold x2Plus Ext.asmData
  simp only [hp]
  have hcond : (parts.length==2 && SectionI.ExteriorTest.UnionFind.partIdx parts 0==
      SectionI.ExteriorTest.UnionFind.partIdx parts 1 &&
      SectionI.ExteriorTest.UnionFind.partIdx parts (2*N)==
      SectionI.ExteriorTest.UnionFind.partIdx parts (SectionH.CountingExterior.ExteriorMesh.portOuter N 0) &&
      SectionI.ExteriorTest.UnionFind.partIdx parts 0!=SectionI.ExteriorTest.UnionFind.partIdx parts (2*N))=true := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨hl, h01⟩, h2⟩, h0⟩
  rw [SectionH.CountingExterior.ExteriorMesh.iteT hcond]
  simp only [List.all_map, List.all_eq_true, Function.comp_def]
  intro part hpart
  rw [← Ext.viewMesh_eq]
  exact view_strong m N e part (hview part hpart).1 (hview part hpart).2

/-- **Proposition W⁺, reduced**: X2⁺ at the canonical exterior for CON's body. -/
theorem propWPlus_of_obligations (H : W → Nat)
    (h : ∀ x src, BinarySource.parse x=some src → ∃ parts, WComb (srcN x) CanB.e0 parts ∧
      ∀ part, part ∈ parts → WValid (meshOf (Con.bodyData H x)) (srcN x) CanB.e0 part ∧
        WStrongGeom (meshOf (Con.bodyData H x)) (srcN x) CanB.e0 part) :
    ∀ x src, BinarySource.parse x=some src → x2Plus (meshOf (Con.bodyData H x)) (srcN x) CanB.e0=true := by
  intro x src hx
  obtain ⟨parts, hc, hv⟩ := h x src hx
  exact x2Plus_of_obligations _ _ _ parts hc hv

/-- **Theorem B⁺ for the registered strong decider.** -/
theorem canonical_extWS (H : W → Nat) (x1 : W → W → Bool) (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hParse : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.parseMesh (bodyW x)=some (meshOf (Con.bodyData H x)))
    (hDec : ExteriorDecode.decode 1 CanB.e0=true)
    (hX1 : ∀x src, BinarySource.parse x=some src → x1 x CanB.e0=true)
    (hX2P : ∀x src, BinarySource.parse x=some src → x2Plus (meshOf (Con.bodyData H x)) (srcN x) CanB.e0=true) :
    CanonicalSpec (extWSOf x1W asmW bodyW) := by
  refine CanB.canonical_of_x1x2 _ bodyW x1 x2Plus (fun x => meshOf (Con.bodyData H x)) ?_ hParse ?_ hX1 hX2P
  · intro x src e hp
    rw [extWSOf_meaning x1 x1W asmW bodyW h1 hasm x src e hp]
    rfl
  · intro N hN
    rw [Ext.decode_indep N hN]
    exact hDec

/-- Theorem B⁺ from `decode e0`, Proposition C and the W⁺ obligations. -/
theorem theoremBPlus_of_obligations (H : W → Nat) (x1 : W → W → Bool) (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hParse : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.parseMesh (bodyW x)=some (meshOf (Con.bodyData H x)))
    (hDec : ExteriorDecode.decode 1 CanB.e0=true)
    (hX1 : ∀x src, BinarySource.parse x=some src → x1 x CanB.e0=true)
    (hW : ∀ x src, BinarySource.parse x=some src → ∃ parts, WComb (srcN x) CanB.e0 parts ∧
      ∀ part, part ∈ parts → WValid (meshOf (Con.bodyData H x)) (srcN x) CanB.e0 part ∧
        WStrongGeom (meshOf (Con.bodyData H x)) (srcN x) CanB.e0 part) :
    CanonicalSpec (extWSOf x1W asmW bodyW) :=
  canonical_extWS H x1 x1W asmW bodyW h1 hasm hParse hDec hX1 (propWPlus_of_obligations H hW)

/-! ## The assembled strong reduction -/

/-- **The strong reduction from the parts.** Everything about `extWS` (`PolyTime`,
`ExtDecodes`, Theorem B⁺, `hUa⁺`, `hUb⁺`) is supplied by this component's theorems; what remains
is listed in the hypotheses. -/
theorem strong_reduction_from_parts (H : W → Nat) (bodyW : W → W) (enc : BinaryTarget.Data → W)
    (x1 : W → W → Bool) (x1W asmW : W → W) (geo : W → W → Bool)
    (hbody : PolyTime bodyW) (h1P : PolyTime x1W) (haP : PolyTime asmW)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc (Con.bodyData H)) (hV : TheoremVSpec (Con.bodyData H))
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hCheck : CheckSpec (fun x => meshOf (Con.bodyData H x)) geo)
    (hDecS : DecodedSpec (fun x => meshOf (Con.bodyData H x)))
    (hH2a : H2aSpec (fun x => meshOf (Con.bodyData H x)))
    (hH2b : H2bSpec (fun x => meshOf (Con.bodyData H x)))
    (hUaF : UaForwardSpec (fun x => meshOf (Con.bodyData H x)) (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hUbF : UbForwardSpec (fun x => meshOf (Con.bodyData H x)) (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hDec : ExteriorDecode.decode 1 CanB.e0=true)
    (hX1 : ∀x src, BinarySource.parse x=some src → x1 x CanB.e0=true)
    (hX2P : ∀x src, BinarySource.parse x=some src → x2Plus (meshOf (Con.bodyData H x)) (srcN x) CanB.e0=true)
    (hNG : NGForwardSpec (fun x => meshOf (Con.bodyData H x)) bodyW)
    (hSF : StrongForwardSpec (fun x => meshOf (Con.bodyData H x)) (extWSOf x1W asmW bodyW)) :
    MultiplicativePolyReduction BinarySource.count StrongTarget.count :=
  strong_reduction_from_contract bodyW enc (Con.bodyData H) (extWSOf x1W asmW bodyW) geo hbody
    (extWSOf_polyTime x1W asmW bodyW h1P haP hbody) hEnc hMean hV (extWSOf_decodes x1W asmW bodyW)
    (canonical_extWS H x1 x1W asmW bodyW h1 hasm (hParse_of_contract bodyW enc _ hEnc hMean hV) hDec hX1 hX2P)
    hCheck
    (uaS_of_parts _ x1W asmW bodyW geo hasm (Fib.edgeCount_of_theoremV _ hV) hCheck hDecS hH2a hH2b hUaF hNG)
    hH2a hH2b
    (ubS_of_forward _ x1W asmW bodyW geo hasm hCheck hUbF hSF)

end ConvexUnfolding.SectionI.Strong.Hyp
