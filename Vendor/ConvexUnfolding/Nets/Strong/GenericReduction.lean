module

public import ConvexUnfolding.Nets.Strong.StrongVerifier
public import ConvexUnfolding.Nets.Body.Interface

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The reduction from the contract, generic in the mask check; the strong instance

Module `ConvexUnfolding.Nets.Strong.GenericReduction`.

The `Reduction.Geometry.reduction_from_geometry` and the `Interface.reduction_from_contract` are stated for the weak check
`MaskAdapter.check` and the count `BinaryTarget.count`. Their proofs use the
check only through `SectionG.AllMaskCount.all_mask_count`, which is generic in
the check. This module redoes the assembly for an arbitrary mask check
`chk : MaskAdapter.Mesh → W → Bool` and the count `countOf chk` built exactly
like `BinaryTarget.count`:

* `reduction_from_count_identity_gen`, `reduction_from_theorems_B_C_gen`,
  `reduction_from_geometry_normalizer_gen`, `reduction_from_geometry_gen`,
  `reduction_from_contract_gen` (same constructor, same hypotheses, with `chk` in
  place of `MaskAdapter.check`; the query and factor programs
  `queryW`, `factorW`, `normalizerW` are reused unchanged);
* `binary_count_eq : BinaryTarget.count = countOf MaskAdapter.check` and
  `reduction_from_contract_weak`, which recovers the inherited statement
  (sanity check of the generalization);
* `strong_count_eq : StrongTarget.count = countOf StrongTarget.check`.

**Strong instance.** `geoPlus mesh geo x m := geo x m && checkStrong …` is the
strong non-overlap half. Reused from the weak contract: `hCheck` (the weak
`CheckSpec` gives the strong one, `checkSpec_strong_of_weak`), `hH2a`, `hH2b`
(monotone, `h2aSpec_strong_of_weak`, `h2bSpec_strong_of_weak`), and
`EncodeSpec`, `BodyMeaning`, `TheoremVSpec`. New hypotheses: a registered
strong exterior decider `extW⁺` (`X2⁺`) with `PolyTime`, `ExtDecodes`,
Theorem B⁺ (`CanonicalSpec extW⁺`), `hUa⁺` (strongly accepted masks have
`extW⁺`-accepted exterior part) and `hUb⁺` (`UbSpec` with `extW⁺` and `geoPlus`).

* `strong_reduction_from_contract … : MultiplicativePolyReduction BinarySource.count StrongTarget.count`;
* `strong_classification_from_contract … : NPComplete StrongTarget.language ∧
  BinaryMetricSharpPComplete StrongTarget.count`.

None of the geometric hypotheses is discharged here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Strong.GenericReduction

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.Reduction.SourceShape
open ConvexUnfolding.SectionH.Reduction.Programs
open ConvexUnfolding.SectionH.Reduction.Normalizer
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Interface (layoutOf Kext meshOf EncodeSpec BodyMeaning TheoremVSpec
  ExtDecodes CanonicalSpec CheckSpec UaSpec H2aSpec H2bSpec UbSpec hParse_of_contract srcN_of_parse)

/-! ### The count of an arbitrary mask check -/

/-- Built exactly like `BinaryTarget.count`. -/
def countOf (chk : MaskAdapter.Mesh → Complexity.Word → Bool) (bits : Complexity.Word) : Nat :=
  match BinaryTarget.parseMesh bits with
  | none => 0
  | some m => countWords m.edges.length (chk m)

theorem binary_count_eq : BinaryTarget.count=countOf MaskAdapter.check := by
  funext bits
  unfold BinaryTarget.count countOf
  rfl

theorem strong_count_eq : StrongTarget.count=countOf StrongTarget.check := by
  funext bits
  unfold StrongTarget.count countOf
  rfl

theorem countOf_false (chk : MaskAdapter.Mesh → Complexity.Word → Bool) : countOf chk [false]=0 := by
  unfold countOf
  rw [show BinaryTarget.parseMesh [false]=none by simp [BinaryTarget.parseMesh, target_parse_false]]

theorem countOf_of_parseMesh (chk : MaskAdapter.Mesh → Complexity.Word → Bool) (w : Complexity.Word)
    (m : MaskAdapter.Mesh) (h : BinaryTarget.parseMesh w=some m) :
    countOf chk w=countWords m.edges.length (chk m) := by
  unfold countOf
  rw [h]

/-! ### Generic reductions -/

theorem reduction_from_count_identity_gen (chk : MaskAdapter.Mesh → Complexity.Word → Bool)
    (body gRaw : Complexity.Word → Complexity.Word)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hcount : ∀x src, BinarySource.parse x=some src →
      countOf chk (body x)=
        2^(BinarySource.compileSource src).triples*max 1 (value (gRaw x))*BinarySource.count x) :
    MultiplicativePolyReduction BinarySource.count (countOf chk) := by
  refine ⟨queryW body, factorW gRaw, queryW_polyTime body hbody, factorW_polyTime gRaw hg,
    factorW_pos gRaw, ?_⟩
  intro x
  cases h : BinarySource.parse x with
  | none =>
    rw [queryW_invalid body x h, countOf_false, (BinarySource.malformed_zero x h).1]
    simp
  | some src =>
    rw [queryW_valid body x src h, hcount x src h, factorW_value_valid gRaw x src h]

theorem reduction_from_theorems_B_C_gen (chk : MaskAdapter.Mesh → Complexity.Word → Bool)
    (body gRaw : Complexity.Word → Complexity.Word)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hB : ∀x src, BinarySource.parse x=some src → 0<value (gRaw x))
    (hC : ∀x src, BinarySource.parse x=some src →
      countOf chk (body x)=
        2^(BinarySource.compileSource src).triples*value (gRaw x)*BinarySource.count x) :
    MultiplicativePolyReduction BinarySource.count (countOf chk) :=
  reduction_from_count_identity_gen chk body gRaw hbody hg (by
    intro x src h
    rw [hC x src h, Nat.max_eq_right (hB x src h)])

theorem reduction_from_geometry_normalizer_gen (chk : MaskAdapter.Mesh → Complexity.Word → Bool)
    (body gRaw : Complexity.Word → Complexity.Word)
    (mesh : Complexity.Word → MaskAdapter.Mesh) (L : Complexity.Word → Layout)
    (geo extAcc : Complexity.Word → Complexity.Word → Bool)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (body x)=some (mesh x))
    (hEdges : ∀x src, BinarySource.parse x=some src → (L x).nE=(mesh x).edges.length)
    (hFactor : ∀x src, BinarySource.parse x=some src → value (gRaw x)=countWords (L x).nX (extAcc x))
    (hCanonical : ∀x src, BinarySource.parse x=some src →
      ∃e0 : Complexity.Word, e0.length=(L x).nX ∧ extAcc x e0=true)
    (hFrame : ∀x src, BinarySource.parse x=some src →
      FrameIncidence (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
        (L x).port (L x).portOuter)
    (hLabels : ∀x src, BinarySource.parse x=some src →
      LabelPartition (L x).nE (L x).nX (3*(3*(BinarySource.compileSource src).triples))
        (L x).extPos (L x).srcPos (L x).posLabel)
    (hCheck : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(L x).nE →
      (chk (mesh x) m=true ↔
        FullTree (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
          (ext (L x) m) (srcOf src (L x) m) ∧ geo x m=true))
    (hDecode : ∀x src, BinarySource.parse x=some src → ∀e : Complexity.Word, extAcc x e=true →
      DecodedForest (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
        (L x).port (L x).portOuter e)
    (hUa : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(L x).nE →
      chk (mesh x) m=true → extAcc x (ext (L x) m)=true)
    (hH2a : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(L x).nE →
      chk (mesh x) m=true → ∀o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m) o →
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
        (BinarySource.compileSource src).target ∧
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
        2*(BinarySource.compileSource src).target ∧
      ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2)
    (hH2b : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(L x).nE →
      chk (mesh x) m=true → ∀ss : List Bool,
      ss.length=(BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀t, t<(BinarySource.compileSource src).triples →
        ((srcOf src (L x) m).drop (9*t)).take 9≠badBlock (ss.getD t false))
    (hUb : ∀x src, BinarySource.parse x=some src → ∀e σ β : Complexity.Word, extAcc x e=true →
      σ.length=3*(BinarySource.compileSource src).triples →
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
      β.length=(BinarySource.compileSource src).triples → geo x (forwardMask (L x) σ β e)=true) :
    MultiplicativePolyReduction BinarySource.count (countOf chk) := by
  apply reduction_from_theorems_B_C_gen chk body gRaw hbody hg
  · intro x src h
    rw [hFactor x src h]
    exact (countWords_pos_iff _ _).mpr (hCanonical x src h)
  · intro x src h
    rw [countOf_of_parseMesh chk (body x) (mesh x) (hParse x src h), ← hEdges x src h, hFactor x src h]
    exact all_mask_count x src (L x) (chk (mesh x)) (geo x) (extAcc x) h
      (hFrame x src h) (hLabels x src h) (hCheck x src h) (hDecode x src h) (hUa x src h)
      (hH2a x src h) (hH2b x src h) (hUb x src h)

theorem reduction_from_geometry_gen (chk : MaskAdapter.Mesh → Complexity.Word → Bool)
    (body : Complexity.Word → Complexity.Word)
    (extW : Complexity.Word → Complexity.Word) (K : Nat)
    (mesh : Complexity.Word → MaskAdapter.Mesh) (L : Complexity.Word → Layout)
    (geo : Complexity.Word → Complexity.Word → Bool)
    (hbody : PolyTime body) (hext : PolyTime extW)
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (body x)=some (mesh x))
    (hCanonical : ∀x src, BinarySource.parse x=some src →
      ∃e0 : Complexity.Word, e0.length=K ∧ extAccOf extW x e0=true)
    (hFrame : ∀x src, BinarySource.parse x=some src →
      FrameIncidence (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
        (L x).port (L x).portOuter)
    (hLabels : ∀x src, BinarySource.parse x=some src →
      LabelPartition (mesh x).edges.length K (3*(3*(BinarySource.compileSource src).triples))
        (L x).extPos (L x).srcPos (L x).posLabel)
    (hCheck : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
      (chk (mesh x) m=true ↔
        FullTree (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
          (extPart K (L x).extPos m) (srcOf src (L x) m) ∧ geo x m=true))
    (hDecode : ∀x src, BinarySource.parse x=some src → ∀e : Complexity.Word, extAccOf extW x e=true →
      DecodedForest (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
        (L x).port (L x).portOuter e)
    (hUa : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
      chk (mesh x) m=true → extAccOf extW x (extPart K (L x).extPos m)=true)
    (hH2a : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
      chk (mesh x) m=true → ∀o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m) o →
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
        (BinarySource.compileSource src).target ∧
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
        2*(BinarySource.compileSource src).target ∧
      ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2)
    (hH2b : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
      chk (mesh x) m=true → ∀ss : List Bool,
      ss.length=(BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀t, t<(BinarySource.compileSource src).triples →
        ((srcOf src (L x) m).drop (9*t)).take 9≠badBlock (ss.getD t false))
    (hUb : ∀x src, BinarySource.parse x=some src → ∀e σ β : Complexity.Word, extAccOf extW x e=true →
      σ.length=3*(BinarySource.compileSource src).triples →
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
      β.length=(BinarySource.compileSource src).triples →
      geo x (glue (mesh x).edges.length (L x).posLabel e (srcWord (recover σ) β))=true) :
    MultiplicativePolyReduction BinarySource.count (countOf chk) := by
  let L' : Complexity.Word → Layout := fun x => { L x with nE := (mesh x).edges.length, nX := K }
  have hF : ∀x src, BinarySource.parse x=some src →
      value (normalizerW extW K x)=countWords (L' x).nX (extAccOf extW x) := by
    intro x src _
    rw [normalizerW_value]
    rfl
  exact reduction_from_geometry_normalizer_gen chk body (normalizerW extW K) mesh L' geo (extAccOf extW)
    hbody (normalizerW_polyTime extW hext K) hParse (fun _ _ _ => rfl) hF hCanonical hFrame hLabels
    hCheck hDecode hUa hH2a hH2b hUb

/-! ### Generic contract -/

def CheckSpecG (chk : MaskAdapter.Mesh → Complexity.Word → Bool) (mesh : Complexity.Word → MaskAdapter.Mesh)
    (geo : Complexity.Word → Complexity.Word → Bool) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
    (chk (mesh x) m=true ↔
      FullTree (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext (layoutOf x).extEnds
        (extPart Kext (layoutOf x).extPos m) (srcOf src (layoutOf x) m) ∧ geo x m=true)

def UaSpecG (chk : MaskAdapter.Mesh → Complexity.Word → Bool) (mesh : Complexity.Word → MaskAdapter.Mesh)
    (extW : Complexity.Word → Complexity.Word) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
    chk (mesh x) m=true → extAccOf extW x (extPart Kext (layoutOf x).extPos m)=true

def H2aSpecG (chk : MaskAdapter.Mesh → Complexity.Word → Bool) (mesh : Complexity.Word → MaskAdapter.Mesh) :
    Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
    chk (mesh x) m=true → ∀o,
    IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
    SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
      (BinarySource.compileSource src).target ∧
    SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
      2*(BinarySource.compileSource src).target ∧
    ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2

def H2bSpecG (chk : MaskAdapter.Mesh → Complexity.Word → Bool) (mesh : Complexity.Word → MaskAdapter.Mesh) :
    Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
    chk (mesh x) m=true → ∀ss : List Bool,
    ss.length=(BinarySource.compileSource src).triples →
    IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m)
      (CountingPadding.owners (liftBits ss)) →
    ∀t, t<(BinarySource.compileSource src).triples →
      ((srcOf src (layoutOf x) m).drop (9*t)).take 9≠badBlock (ss.getD t false)

theorem checkSpecG_weak (mesh : Complexity.Word → MaskAdapter.Mesh) (geo : Complexity.Word → Complexity.Word → Bool) :
    CheckSpecG MaskAdapter.check mesh geo ↔ CheckSpec mesh geo := Iff.rfl
theorem uaSpecG_weak (mesh : Complexity.Word → MaskAdapter.Mesh) (extW : Complexity.Word → Complexity.Word) :
    UaSpecG MaskAdapter.check mesh extW ↔ UaSpec mesh extW := Iff.rfl
theorem h2aSpecG_weak (mesh : Complexity.Word → MaskAdapter.Mesh) :
    H2aSpecG MaskAdapter.check mesh ↔ H2aSpec mesh := Iff.rfl
theorem h2bSpecG_weak (mesh : Complexity.Word → MaskAdapter.Mesh) :
    H2bSpecG MaskAdapter.check mesh ↔ H2bSpec mesh := Iff.rfl

/-- **The reduction from the contract, for any mask check.** Same
constructor and hypotheses as `Interface.reduction_from_contract`, with `chk`
in place of `MaskAdapter.check`. -/
theorem reduction_from_contract_gen (chk : MaskAdapter.Mesh → Complexity.Word → Bool)
    (bodyW : Complexity.Word → Complexity.Word) (enc : BinaryTarget.Data → Complexity.Word)
    (bodyData : Complexity.Word → BinaryTarget.Data) (extW : Complexity.Word → Complexity.Word)
    (geo : Complexity.Word → Complexity.Word → Bool)
    (hbody : PolyTime bodyW) (hext : PolyTime extW)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc bodyData) (hV : TheoremVSpec bodyData)
    (hDec : ExtDecodes extW) (hB : CanonicalSpec extW)
    (hCheck : CheckSpecG chk (fun x => meshOf (bodyData x)) geo)
    (hUa : UaSpecG chk (fun x => meshOf (bodyData x)) extW)
    (hH2a : H2aSpecG chk (fun x => meshOf (bodyData x)))
    (hH2b : H2bSpecG chk (fun x => meshOf (bodyData x)))
    (hUb : UbSpec (fun x => meshOf (bodyData x)) extW geo) :
    MultiplicativePolyReduction BinarySource.count (countOf chk) := by
  refine reduction_from_geometry_gen chk bodyW extW Kext (fun x => meshOf (bodyData x)) layoutOf geo
    hbody hext (hParse_of_contract bodyW enc bodyData hEnc hMean hV) hB ?_ ?_ hCheck ?_ hUa hH2a hH2b hUb
  · intro x src h
    have hN : 1≤3*(BinarySource.compileSource src).triples := ExteriorCount.nSrc_pos x src h
    have e := srcN_of_parse h
    simp only [layoutOf, ExteriorCount.layout, Kext, e]
    exact ExteriorMesh.frame_incidence _ hN
  · intro x src h
    have e := srcN_of_parse h
    have hl := (hV x src h).2.2
    simp only [hl, layoutOf, ExteriorCount.layout, Kext, e]
    exact ExteriorMesh.label_partition _
  · intro x src h e he
    have hN : 1≤3*(BinarySource.compileSource src).triples := ExteriorCount.nSrc_pos x src h
    have hd := hDec x src h e he
    have en := srcN_of_parse h
    rw [en] at hd
    simp only [layoutOf, ExteriorCount.layout, Kext, en]
    exact ExteriorDecode.decode_sound _ hN e hd

/-- Sanity check: the generic theorem at `chk = MaskAdapter.check` gives the
inherited conclusion. -/
theorem reduction_from_contract_weak (bodyW : Complexity.Word → Complexity.Word)
    (enc : BinaryTarget.Data → Complexity.Word)
    (bodyData : Complexity.Word → BinaryTarget.Data) (extW : Complexity.Word → Complexity.Word)
    (geo : Complexity.Word → Complexity.Word → Bool)
    (hbody : PolyTime bodyW) (hext : PolyTime extW)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc bodyData) (hV : TheoremVSpec bodyData)
    (hDec : ExtDecodes extW) (hB : CanonicalSpec extW)
    (hCheck : CheckSpec (fun x => meshOf (bodyData x)) geo)
    (hUa : UaSpec (fun x => meshOf (bodyData x)) extW)
    (hH2a : H2aSpec (fun x => meshOf (bodyData x)))
    (hH2b : H2bSpec (fun x => meshOf (bodyData x)))
    (hUb : UbSpec (fun x => meshOf (bodyData x)) extW geo) :
    MultiplicativePolyReduction BinarySource.count BinaryTarget.count := by
  rw [binary_count_eq]
  exact reduction_from_contract_gen MaskAdapter.check bodyW enc bodyData extW geo hbody hext hEnc hMean
    hV hDec hB hCheck hUa hH2a hH2b hUb

/-! ### The strong instance -/

/-- The strong non-overlap half: the weak half and the closed-contact scan of
the canonical development of the traversal records. -/
def geoPlus (mesh : Complexity.Word → MaskAdapter.Mesh) (geo : Complexity.Word → Complexity.Word → Bool)
    (x m : Complexity.Word) : Bool :=
  geo x m && StrongTreeChecker.checkStrong (MaskAdapter.records (mesh x) (MaskAdapter.traversal (mesh x) m))
    (DeterministicTreeChecker.candidate (MaskAdapter.records (mesh x) (MaskAdapter.traversal (mesh x) m)))

/-- The weak `hCheck` gives the strong one with `geoPlus`. -/
theorem checkSpec_strong_of_weak (mesh : Complexity.Word → MaskAdapter.Mesh)
    (geo : Complexity.Word → Complexity.Word → Bool) (h : CheckSpec mesh geo) :
    CheckSpecG StrongTarget.check mesh (geoPlus mesh geo) := by
  intro x src hx m hm
  rw [StrongTarget.check_eq, Bool.and_eq_true, h x src hx m hm, geoPlus, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem h2aSpec_strong_of_weak (mesh : Complexity.Word → MaskAdapter.Mesh) (h : H2aSpec mesh) :
    H2aSpecG StrongTarget.check mesh :=
  fun x src hx m hm hc => h x src hx m hm (StrongTarget.check_weak _ _ hc)

theorem h2bSpec_strong_of_weak (mesh : Complexity.Word → MaskAdapter.Mesh) (h : H2bSpec mesh) :
    H2bSpecG StrongTarget.check mesh :=
  fun x src hx m hm hc => h x src hx m hm (StrongTarget.check_weak _ _ hc)

theorem uaSpec_strong_of_weak (mesh : Complexity.Word → MaskAdapter.Mesh)
    (extW : Complexity.Word → Complexity.Word) (h : UaSpec mesh extW) :
    UaSpecG StrongTarget.check mesh extW :=
  fun x src hx m hm hc => h x src hx m hm (StrongTarget.check_weak _ _ hc)

/-- **The strong reduction from the contract, general form**: the strong check
spec, `hUa`, `hH2a`, `hH2b` stated for `StrongTarget.check` with an arbitrary
strong non-overlap half `geoS`. -/
theorem strong_reduction_from_contract_gen (bodyW : Complexity.Word → Complexity.Word)
    (enc : BinaryTarget.Data → Complexity.Word)
    (bodyData : Complexity.Word → BinaryTarget.Data) (extWS : Complexity.Word → Complexity.Word)
    (geoS : Complexity.Word → Complexity.Word → Bool)
    (hbody : PolyTime bodyW) (hext : PolyTime extWS)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc bodyData) (hV : TheoremVSpec bodyData)
    (hDec : ExtDecodes extWS) (hB : CanonicalSpec extWS)
    (hCheck : CheckSpecG StrongTarget.check (fun x => meshOf (bodyData x)) geoS)
    (hUa : UaSpecG StrongTarget.check (fun x => meshOf (bodyData x)) extWS)
    (hH2a : H2aSpecG StrongTarget.check (fun x => meshOf (bodyData x)))
    (hH2b : H2bSpecG StrongTarget.check (fun x => meshOf (bodyData x)))
    (hUb : UbSpec (fun x => meshOf (bodyData x)) extWS geoS) :
    MultiplicativePolyReduction BinarySource.count StrongTarget.count := by
  rw [strong_count_eq]
  exact reduction_from_contract_gen StrongTarget.check bodyW enc bodyData extWS geoS hbody hext hEnc
    hMean hV hDec hB hCheck hUa hH2a hH2b hUb

/-- **The strong reduction from the contract.** The weak `hCheck`, `hH2a`,
`hH2b` are reused; the new hypotheses concern the strong exterior decider
`extWS` (`X2⁺`): `PolyTime`, `ExtDecodes`, Theorem B⁺, `hUa⁺`, and `hUb⁺` with
the strong non-overlap half `geoPlus`. -/
theorem strong_reduction_from_contract (bodyW : Complexity.Word → Complexity.Word)
    (enc : BinaryTarget.Data → Complexity.Word)
    (bodyData : Complexity.Word → BinaryTarget.Data) (extWS : Complexity.Word → Complexity.Word)
    (geo : Complexity.Word → Complexity.Word → Bool)
    (hbody : PolyTime bodyW) (hext : PolyTime extWS)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc bodyData) (hV : TheoremVSpec bodyData)
    (hDec : ExtDecodes extWS) (hB : CanonicalSpec extWS)
    (hCheck : CheckSpec (fun x => meshOf (bodyData x)) geo)
    (hUa : UaSpecG StrongTarget.check (fun x => meshOf (bodyData x)) extWS)
    (hH2a : H2aSpec (fun x => meshOf (bodyData x)))
    (hH2b : H2bSpec (fun x => meshOf (bodyData x)))
    (hUb : UbSpec (fun x => meshOf (bodyData x)) extWS (geoPlus (fun x => meshOf (bodyData x)) geo)) :
    MultiplicativePolyReduction BinarySource.count StrongTarget.count :=
  strong_reduction_from_contract_gen bodyW enc bodyData extWS _ hbody hext hEnc hMean hV hDec hB
    (checkSpec_strong_of_weak _ geo hCheck) hUa (h2aSpec_strong_of_weak _ hH2a)
    (h2bSpec_strong_of_weak _ hH2b) hUb

/-- The classification of the strong target under the strong contract. -/
theorem strong_classification_from_contract (bodyW : Complexity.Word → Complexity.Word)
    (enc : BinaryTarget.Data → Complexity.Word)
    (bodyData : Complexity.Word → BinaryTarget.Data) (extWS : Complexity.Word → Complexity.Word)
    (geo : Complexity.Word → Complexity.Word → Bool)
    (hbody : PolyTime bodyW) (hext : PolyTime extWS)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc bodyData) (hV : TheoremVSpec bodyData)
    (hDec : ExtDecodes extWS) (hB : CanonicalSpec extWS)
    (hCheck : CheckSpec (fun x => meshOf (bodyData x)) geo)
    (hUa : UaSpecG StrongTarget.check (fun x => meshOf (bodyData x)) extWS)
    (hH2a : H2aSpec (fun x => meshOf (bodyData x)))
    (hH2b : H2bSpec (fun x => meshOf (bodyData x)))
    (hUb : UbSpec (fun x => meshOf (bodyData x)) extWS (geoPlus (fun x => meshOf (bodyData x)) geo)) :
    NPComplete StrongTarget.language ∧ BinaryMetricSharpPComplete StrongTarget.count :=
  StrongVerifier.strong_target_classification
    (strong_reduction_from_contract bodyW enc bodyData extWS geo hbody hext hEnc hMean hV hDec hB
      hCheck hUa hH2a hH2b hUb)

/-- The strong analogue of `Reduction.Geometry.reduction_from_geometry`. -/
theorem strong_reduction_from_geometry (body : Complexity.Word → Complexity.Word)
    (extWS : Complexity.Word → Complexity.Word) (K : Nat)
    (mesh : Complexity.Word → MaskAdapter.Mesh) (L : Complexity.Word → Layout)
    (geoS : Complexity.Word → Complexity.Word → Bool)
    (hbody : PolyTime body) (hext : PolyTime extWS)
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (body x)=some (mesh x))
    (hCanonical : ∀x src, BinarySource.parse x=some src →
      ∃e0 : Complexity.Word, e0.length=K ∧ extAccOf extWS x e0=true)
    (hFrame : ∀x src, BinarySource.parse x=some src →
      FrameIncidence (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
        (L x).port (L x).portOuter)
    (hLabels : ∀x src, BinarySource.parse x=some src →
      LabelPartition (mesh x).edges.length K (3*(3*(BinarySource.compileSource src).triples))
        (L x).extPos (L x).srcPos (L x).posLabel)
    (hCheck : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
      (StrongTarget.check (mesh x) m=true ↔
        FullTree (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
          (extPart K (L x).extPos m) (srcOf src (L x) m) ∧ geoS x m=true))
    (hDecode : ∀x src, BinarySource.parse x=some src → ∀e : Complexity.Word, extAccOf extWS x e=true →
      DecodedForest (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
        (L x).port (L x).portOuter e)
    (hUa : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
      StrongTarget.check (mesh x) m=true → extAccOf extWS x (extPart K (L x).extPos m)=true)
    (hH2a : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
      StrongTarget.check (mesh x) m=true → ∀o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m) o →
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
        (BinarySource.compileSource src).target ∧
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
        2*(BinarySource.compileSource src).target ∧
      ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2)
    (hH2b : ∀x src, BinarySource.parse x=some src → ∀m : Complexity.Word, m.length=(mesh x).edges.length →
      StrongTarget.check (mesh x) m=true → ∀ss : List Bool,
      ss.length=(BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀t, t<(BinarySource.compileSource src).triples →
        ((srcOf src (L x) m).drop (9*t)).take 9≠badBlock (ss.getD t false))
    (hUb : ∀x src, BinarySource.parse x=some src → ∀e σ β : Complexity.Word, extAccOf extWS x e=true →
      σ.length=3*(BinarySource.compileSource src).triples →
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
      β.length=(BinarySource.compileSource src).triples →
      geoS x (glue (mesh x).edges.length (L x).posLabel e (srcWord (recover σ) β))=true) :
    MultiplicativePolyReduction BinarySource.count StrongTarget.count := by
  rw [strong_count_eq]
  exact reduction_from_geometry_gen StrongTarget.check body extWS K mesh L geoS hbody hext hParse
    hCanonical hFrame hLabels hCheck hDecode hUa hH2a hH2b hUb

end ConvexUnfolding.SectionI.Strong.GenericReduction
