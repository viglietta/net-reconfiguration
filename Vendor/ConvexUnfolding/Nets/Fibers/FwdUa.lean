module

public import ConvexUnfolding.Nets.Fibers.FwdCert
public import ConvexUnfolding.Nets.Fibers.FwdCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition U(a) on forward masks (T′ case 1), reduced to lemma-level hypotheses

AMB §7.4 (a): let `e` be decoded, `σ` a padded solution, `β` routing bits, and suppose the
forward mask `m = F(σ, β, e)` is accepted. X2 holds because class-1 pairs are exact (§7.1). If X1
failed, Lemma 7.2 (with Lemmas 5.1, 6.8, 6.10) would give a first-order rejection of a pair of
source-free faces in different assemblies, and by T (case 1 of T′) the developed triangles would
overlap, contradicting acceptance.

Exterior acceptance is read through EXT's meaning theorem (`Ext.extWOfP_meaning`,
`Ext.extWOf_asm_meaning`): `extAccOf extW x e = decode (srcN x) e && accP x1 bodyW x e`, with
`accP x1 bodyW x e = x1 x e && x2 (mesh x) (srcN x) e` once `parseMesh (bodyW x) = mesh x`.

Named lemma-level hypotheses (exact statements below; proof routes in the docstrings and in
the design notes, section FIB4c):
* `ExtMeaning` (EXT; proved by `Ext.extWOfP_meaning` for `extWOfP x1W x2W bodyW`);
* `ParseSpec` (interface `hParse_of_contract`);
* `Class1FwdSpec` — AMB §7.1 "class 1 is exact" (X2 from acceptance of the forward mask);
* `TFwdSpec` — Corollary T as a parameter for forward masks (TT's `CorTF`, `corT_con_body`),
  with the development, flat layout and first-order field of the tree (`TData`), and the
  thresholds `ds x` (`δ_ref`) and `dr x` (`μ_*`) above TT's `C` and `Γ`;
* `Lemma72RejSpec` — the rejection half of AMB Lemma 7.2 (with Lemmas 5.1, 6.8, 6.10 and the
  definition of X1): if X1 fails on a decoded exterior, some pair of distinct faces of the
  forward tree has a first-order rejection (`FwdK.Rejection`) in its flat layout and field;
* `FwdK.TriSAT` — the separating-axis converse for triangles (pure plane geometry).

Proved: `uaForward_of_lemmas : … → Fib.UaForwardSpec mesh extW` (for any mesh family) and
`uaForward_con` (for CON's mesh at any `H`). The global geometric NP/#P classification is **not**
proved here, and none of the named hypotheses is discharged.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdA

open Complexity
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdC

/-! ## EXT's meaning and the parsed mesh -/

/-- EXT's meaning of `extW` (the conclusion of `Ext.extWOfP_meaning` / `extWOf_asm_meaning`). -/
def ExtMeaning (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e : W,
    extAccOf extW x e=(ExteriorDecode.decode (srcN x) e && Ext.accP x1 bodyW x e)

/-- The registered constructor parses to the mesh (interface `hParse_of_contract`). -/
def ParseSpec (bodyW : W → W) (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (bodyW x)=some (mesh x)

theorem extDecodes_of_meaning (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W)
    (h : ExtMeaning extW x1 bodyW) : ExtDecodes extW := by
  intro x src hp e he
  rw [h x src hp e] at he
  simp only [Bool.and_eq_true] at he
  exact he.1

/-- Acceptance of a decoded exterior is X1 ∧ X2 on the parsed mesh. -/
theorem acc_iff (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W) (mesh : W → MaskAdapter.Mesh)
    (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW mesh) (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x=some src) (e : W) :
    extAccOf extW x e=true ↔
      ExteriorDecode.decode (srcN x) e=true ∧ x1 x e=true ∧ Ext.x2 (mesh x) (srcN x) e=true := by
  rw [hE x src hp e]
  unfold Ext.accP
  rw [hP x src hp]
  simp only [Bool.and_eq_true]

/-! ## Development data of a tree (TT's side), and Corollary T as a parameter -/

/-- The first-order field is glued across the retained labelled edges of the mask (TT's
`FieldGlued` in the original face numbering). -/
def FieldGluedMask (m : MaskAdapter.Mesh) (mask : List Bool) (V : Nat → Fin 3 → Point Rat) : Prop :=
  ∀ei, ei<m.edges.length → mask.getD ei false=true →
    V (MaskAdapter.edgeAt m ei).face0 (MaskAdapter.edgeAt m ei).left0 =
        V (MaskAdapter.edgeAt m ei).face1 (MaskAdapter.edgeAt m ei).left1 ∧
      V (MaskAdapter.edgeAt m ei).face0 (MaskAdapter.edgeAt m ei).right0 =
        V (MaskAdapter.edgeAt m ei).face1 (MaskAdapter.edgeAt m ei).right1

/-- **Development data of the tree `mask`** (FHT §4.1, AMB hypothesis T): a mask unfolding `X`
(the development `Dev(m)`), a flat layout `Lay` glued along the retained hinges, a first-order
field `V` of the tree itself (glued, strain of the corner heights `Hgt`), TT's Corollary T
(`CorTF`) with constants `C`, `Γ` and admissible weights `Adm`, counterclockwise developed and
layout faces, and admissibility of the corner weights and of the three parallel weights. -/
def TData (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Hgt : Nat → Fin 3 → Rat) (Adm : Wt → Prop) (C Γ : Rat) : Prop :=
  MaskUnfolding m mask X ∧ MaskAdapter.MaskGlued m mask Lay ∧ FieldGluedMask m mask V ∧
  FieldStrain m.faces.length Lay Hgt 0 V ∧ CorTF m.faces.length X Lay V Adm C Γ ∧
  (∀f, f<m.faces.length → Counterclockwise (X f) ∧ Counterclockwise (Lay f)) ∧
  (∀w ∈ U3, Adm w) ∧ (∀w ∈ P3, Adm w)

/-- **Corollary T on forward masks (parameter; T′).** Every forward mask of a decoded exterior,
a padded solution and routing bits has development data whose constants lie below the
thresholds `ds x` (for `δ_ref`) and `dr x` (for `μ_*`). TT: `corT_con_body` (with its named
reference-level hypotheses) gives `CorTF` with `C = power(25+2·bitLength(1799+2N))·tSched H x`,
`Γ = GammaFHT (gammaExponent p) N T`; `Γ < μ_*` follows from `HSchedule.gamma_lines`, `C < δ_ref`
from (K-ref)/(K-det) of `HSchedule.rows`. -/
def TFwdSpec (mesh : W → MaskAdapter.Mesh) (ds dr : W → Rat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    ∃X Lay V Hgt Adm C Γ, TData (mesh x) (fwd (mesh x) x e σ β) X Lay V Hgt Adm C Γ ∧ C<ds x ∧ Γ<dr x

/-! ## The lemma-level hypotheses of U(a) -/

/-- **Class 1 is exact (AMB §7.1), on forward masks.** If the forward mask is accepted, X2
holds. Proof route: each fixed assembly is a subtree of `m` (Lemma 3.8.4: `x2`'s two parts and
port conditions are combinatorial consequences of D5–D7 and the source patch); the development
of a subtree is the restriction of `Dev(m)` (TT S1, `mask_disjoint_of_check`, gives pairwise
disjointness of `Dev(m)`); `ViewExtract.viewMesh` is that subtree with its hinges, so
`MaskAdapter.check_correct` on the view mesh gives each part's check. -/
def Class1FwdSpec (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    MaskAdapter.check (mesh x) (fwd (mesh x) x e σ β)=true → Ext.x2 (mesh x) (srcN x) e=true

/-- **AMB Lemma 7.2, rejection half (with Lemmas 5.1, 6.8, 6.10 and the definition of X1).**
For the forward tree of a decoded exterior with loads `(T, 2T, 0)` (a padded solution) and any
development data, if X1 rejects `e` then some pair of distinct faces has a first-order rejection
in the flat layout and the first-order field of the tree, with thresholds `ds x`, `dr x`.
Proof route: X1 false ⇒ (`x1Of` definition) `e` is ineligible (a cross-assembly pair of type
(b) of Lemma 5.1), or a shared point (type (c)) has all tight rows `≤ 0`, or a shared edge
(type (d)) has an endpoint row `≤ 0`; Lemma 6.8 (`Ext.x1_row_gap_con`: `|row| ≥ 2^-J`, needs
`DiagonalForm`, `NoZeroRow`, `StateRowBound`) makes these rows strictly negative, Lemma 6.10 moves
them to the actual field with `|row| > 2^-J/2 ≥ μ_*`; the denominators bound (F9, `2^(-2·917)`)
gives the type-(s) comparisons; the case analysis of Lemma 7.2 ((b): every candidate has a
strictly violating corner; (c): the cone `K` argument; (d): the common-edge argument) then
gives the twelve failing candidates. -/
def Lemma72RejSpec (mesh : W → MaskAdapter.Mesh) (x1 : W → W → Bool) (ds dr : W → Rat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    ∀X Lay V Hgt Adm C Γ, TData (mesh x) (fwd (mesh x) x e σ β) X Lay V Hgt Adm C Γ →
    x1 x e=false → ∃f g, f<(mesh x).faces.length ∧ g<(mesh x).faces.length ∧ f≠g ∧
      Rejection Lay V f g (ds x) (dr x)

/-! ## The reduction -/

/-- **X1 on an accepted forward mask** (AMB §7.4 (a), "implication", X1 part). -/
theorem x1_of_accepted (mesh : W → MaskAdapter.Mesh) (x1 : W → W → Bool) (ds dr : W → Rat)
    (hT : TFwdSpec mesh ds dr) (h72 : Lemma72RejSpec mesh x1 ds dr) (hSAT : TriSAT)
    (x : W) (src : BinarySource.Source) (hp : BinarySource.parse x=some src) (e σ β : W)
    (hd : ExteriorDecode.decode (srcN x) e=true) (hσl : σ.length=3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target)
    (hβ : β.length=(BinarySource.compileSource src).triples)
    (hc : MaskAdapter.check (mesh x) (fwd (mesh x) x e σ β)=true) : x1 x e=true := by
  cases h1 : x1 x e with
  | true => rfl
  | false =>
    obtain ⟨X, Lay, V, Hgt, Adm, C, Γ, hD, hC, hΓ⟩ := hT x src hp e σ β hd hσl hσT hβ
    obtain ⟨hu, _, _, _, hTF, hccw, hAU, hAP⟩ := hD
    obtain ⟨f, g, hf, hg, hfg, hrej⟩ := h72 x src hp e σ β hd hσl hσT hβ X Lay V Hgt Adm C Γ
      ⟨hu, ‹_›, ‹_›, ‹_›, hTF, hccw, hAU, hAP⟩ h1
    have := rej_check_false (mesh x) _ X Lay hu V Adm C Γ hTF f g hf hg hfg hAU hAP (ds x) (dr x) hC hΓ
      (hccw f hf).1 (hccw g hg).1 hSAT hrej
    rw [hc] at this
    exact absurd this (by simp)

/-- **Prop. U(a) on forward masks from the lemma-level hypotheses**, any mesh family. -/
theorem uaForward_of_lemmas (mesh : W → MaskAdapter.Mesh) (extW : W → W) (x1 : W → W → Bool)
    (bodyW : W → W) (ds dr : W → Rat) (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW mesh)
    (hX2 : Class1FwdSpec mesh) (hT : TFwdSpec mesh ds dr) (h72 : Lemma72RejSpec mesh x1 ds dr)
    (hSAT : TriSAT) : Fib.UaForwardSpec mesh extW := by
  intro x src hp e σ β hd hσl hσT hβ hc
  rw [acc_iff extW x1 bodyW mesh hE hP x src hp e]
  exact ⟨hd, x1_of_accepted mesh x1 ds dr hT h72 hSAT x src hp e σ β hd hσl hσT hβ hc,
    hX2 x src hp e σ β hd hσl hσT hβ hc⟩

/-- **Prop. U(a) on forward masks for CON's body**, every coefficient height `H`. -/
theorem uaForward_con (H : W → Nat) (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W)
    (ds dr : W → Rat) (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW (meshCon H))
    (hX2 : Class1FwdSpec (meshCon H)) (hT : TFwdSpec (meshCon H) ds dr)
    (h72 : Lemma72RejSpec (meshCon H) x1 ds dr) (hSAT : TriSAT) :
    Fib.UaForwardSpec (meshCon H) extW :=
  uaForward_of_lemmas (meshCon H) extW x1 bodyW ds dr hE hP hX2 hT h72 hSAT

end ConvexUnfolding.SectionI.Fib.FwdA
