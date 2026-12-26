module

public import ConvexUnfolding.Nets.Strong.StrongView
public import ConvexUnfolding.Nets.Exterior.X2Program
public import ConvexUnfolding.Nets.Strong.GenericReduction

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The strong exterior test `X2⁺ = X2 ∧ NG` and the registered strong exterior decider `extWS`

Module `ConvexUnfolding.Nets.Strong.StrongExterior`,
namespace `ConvexUnfolding.SectionI.Strong.Exterior`.

**Definitions** (prose: the design notes Definition 3.1):

* `ngView m A R`: the closed-contact scan `StrongTreeChecker.checkStrong` of the canonical
  development of the open view mesh `viewMeshA m A R` of one assembly; the glue masks are
  computed from the view's *own* records, i.e. relative to the assembly tree (prose
  Lemma 1.12);
* `ng m N e` (**NG**): `ngView` holds on every assembly of EXT's `asmData N e`;
* `x2Plus m N e` (**X2⁺**): `StrongTarget.check` holds on every assembly view;
* `accPS x1 bodyW x e`: `x1 x e ∧ x2Plus` on the parsed body (strong analogue of EXT's `accP`);
* `x2SWOf asmW`: registered X2⁺ (EXT's front end and view extraction, SL's `checkSW` via
  `StrongView.viewSW`);
* `extWSOf x1W asmW bodyW := Ext.extWOfP x1W (x2SWOf asmW) bodyW`: the registered strong
  exterior decider, built with EXT's own combinator (so EXT's `extWOfP_decodes` applies).

**Proved** (all compile with only `propext`, `Classical.choice`, `Quot.sound`):

* `x2Plus_eq : x2Plus m N e = (Ext.x2 m N e && ng m N e)` (X2⁺ = X2 ∧ NG, literally);
* `x2Plus_iff` (meaning, any ordered field `K`): `x2Plus m N e = true` iff `asmData N e = some l`
  and every view passes the weak `MaskAdapter.check` and satisfies SL's
  `StrongTarget.StrongDevelopment` (every development of the view's records with glued
  hinges, physical metrics and disjoint open triangles has closed faces meeting only in their
  glued parts);
* `x2SWOf_polyTime : PolyTime asmW → PolyTime (x2SWOf asmW)`;
* `x2SWOf_meaning`: under EXT's `asmW` hypothesis,
  `(x2SWOf asmW (pairWords x (pairWords bits e))).headD false =
   (match parseMesh bits with | some m => x2Plus m (srcN x) e | none => false)`;
* `extWSOf_polyTime`, `extWSOf_decodes : Interface.ExtDecodes (extWSOf x1W asmW bodyW)`,
  `extWSOf_meaning` (parallel to EXT's `extWOf_asm_meaning`):
  `extAccOf (extWSOf x1W asmW bodyW) x e = (decode (srcN x) e && accPS x1 bodyW x e)`;
* `extAccOf_strong_eq`: for every `x`, `e`,
  `extAccOf (extWSOf x1W asmW bodyW) x e = (extAccOf (extWOfP x1W (x2WOf asmW) bodyW) x e && ngB bodyW x e)`:
  the strong exterior acceptance is the weak one (EXT's registered `extW`) plus NG.

No geometric statement about any concrete
mesh is proved here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.Exterior

open Complexity
open ConvexUnfolding.SectionE ConvexUnfolding.SectionG
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length edgeWordOf)
open ConvexUnfolding.SectionG.EdgeWordTools (lenLE lenLE_pair lenLE_polyTime)
open ConvexUnfolding.SectionG.MeshRecords
open ConvexUnfolding.SectionG.EdgeIntegration
open ConvexUnfolding.SectionG.RouteTraversal (countW countW_polyTime countW_spec)
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Strong.StrongView
open ConvexUnfolding.SectionI.Interface (W srcN srcN_of_parse)
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate

/-! ### NG and X2⁺ -/

/-- NG on one assembly view: closed-contact scan of the canonical development of the view,
with the glue masks of the view's own records (gluing relative to the assembly tree). -/
def ngView (m : MaskAdapter.Mesh) (A : List Nat) (R : List (Nat × Nat)) : Bool :=
  StrongTreeChecker.checkStrong
    (MaskAdapter.records (viewMeshA m A R).1 (MaskAdapter.traversal (viewMeshA m A R).1 (viewMeshA m A R).2))
    (DeterministicTreeChecker.candidate
      (MaskAdapter.records (viewMeshA m A R).1 (MaskAdapter.traversal (viewMeshA m A R).1 (viewMeshA m A R).2)))

/-- **NG** (prose Definition 3.1): no closed contact beyond gluing within each fixed assembly. -/
def ng (m : MaskAdapter.Mesh) (N : Nat) (e : W) : Bool :=
  match asmData N e with
  | none => false
  | some l => l.all (fun d => ngView m d.1 d.2)

/-- **X2⁺**: the strong mask check on every assembly view. -/
def x2Plus (m : MaskAdapter.Mesh) (N : Nat) (e : W) : Bool :=
  match asmData N e with
  | none => false
  | some l => l.all (fun d => StrongTarget.check (viewMeshA m d.1 d.2).1 (viewMeshA m d.1 d.2).2)

theorem all_and {α : Type} (p q : α → Bool) : ∀ l : List α,
    l.all (fun a => p a && q a)=(l.all p && l.all q)
  | [] => rfl
  | a::l => by
    simp only [List.all_cons, all_and p q l]
    cases p a <;> cases q a <;> simp

/-- **X2⁺ = X2 ∧ NG.** -/
theorem x2Plus_eq (m : MaskAdapter.Mesh) (N : Nat) (e : W) : x2Plus m N e=(x2 m N e && ng m N e) := by
  rw [x2_eq_asm]
  unfold x2Plus ng
  cases asmData N e with
  | none => rfl
  | some l =>
    simp only
    rw [← all_and]
    apply List.all_congr rfl
    intro d
    rw [StrongTarget.check_eq]
    rfl

theorem x2Plus_x2 (m : MaskAdapter.Mesh) (N : Nat) (e : W) (h : x2Plus m N e=true) : x2 m N e=true := by
  rw [x2Plus_eq, Bool.and_eq_true] at h; exact h.1

variable {K : Type u} [Lean.Grind.Field K]
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- **Meaning of X2⁺.** -/
theorem x2Plus_iff (m : MaskAdapter.Mesh) (N : Nat) (e : W) :
    x2Plus m N e=true ↔ ∃ l, asmData N e=some l ∧ ∀ d, d∈l →
      MaskAdapter.check (viewMeshA m d.1 d.2).1 (viewMeshA m d.1 d.2).2=true ∧
      StrongTarget.StrongDevelopment (K:=K) (viewMeshA m d.1 d.2).1 (viewMeshA m d.1 d.2).2 := by
  unfold x2Plus
  cases asmData N e with
  | none => simp
  | some l =>
    simp only [List.all_eq_true, Option.some.injEq, exists_eq_left']
    constructor
    · intro h d hd; exact (StrongTarget.check_iff_weak_strong (K:=K) _ _).mp (h d hd)
    · intro h d hd; exact (StrongTarget.check_iff_weak_strong (K:=K) _ _).mpr (h d hd)

/-- NG on a weakly accepted view is SL's strong development property of that view. -/
theorem ngView_iff (m : MaskAdapter.Mesh) (A : List Nat) (R : List (Nat × Nat))
    (hw : MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2=true) :
    ngView m A R=true ↔ StrongTarget.StrongDevelopment (K:=K) (viewMeshA m A R).1 (viewMeshA m A R).2 := by
  rw [← (StrongTarget.check_iff_weak_strong (K:=K) _ _).trans (and_iff_right hw), StrongTarget.check_eq, hw,
    Bool.true_and]
  rfl

/-! ### The registered X2⁺ -/

/-- Strong test of one assembly: on `pairWords (pairWords F E) (encD d)`. -/
def asmTestS (w : Word) : Word :=
  RegisteredBooleanWords.combine (fun a b => a && b)
    (fun w => allWith inRangeW (pairWords (countW (firstWord (firstWord w))) (firstWord (secondWord w))))
    (fun w => viewSW (pairWords (firstWord (firstWord w)) (pairWords (secondWord (firstWord w)) (secondWord w)))) w

theorem asmTestS_polyTime : PolyTime asmTestS := by
  have f1 : PolyTime (fun w => firstWord (firstWord w)) := polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime
  have f2 : PolyTime (fun w => secondWord (firstWord w)) := polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime
  exact RegisteredBooleanWords.combine_polyTime _ _ _
    (polyTime_comp (g:=allWith inRangeW) (allWith_polyTime _ inRangeW_polyTime)
      (pairWith_polyTime _ _ (polyTime_comp (g:=countW) countW_polyTime f1)
        (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)))
    (polyTime_comp (g:=viewSW) viewSW_polyTime (pairWith_polyTime _ _ f1 (pairWith_polyTime _ _ f2 secondWord_polyTime)))

/-- **Registered X2⁺**, on `pairWords x (pairWords bits e)` (EXT's `x2WOf` with the strong view test). -/
def x2SWOf (asmW : W → W) : W → W :=
  RegisteredBooleanWords.combine (fun a b => a && b)
    (fun w => MeshCheck.parseOkW (firstWord (secondWord w)))
    (RegisteredBooleanWords.combine (fun a b => a && b)
      (fun w => firstWord (asmW (pairWords (firstWord w) (secondWord (secondWord w)))))
      (fun w => allWith asmTestS (pairWords
        (pairWords (faceWordsW (HullPipeline.listsOf (firstWord (secondWord w))))
          (secondWord (edgeWordsOfBits (firstWord (secondWord w)))))
        (secondWord (asmW (pairWords (firstWord w) (secondWord (secondWord w))))))))

theorem x2SWOf_polyTime (asmW : W → W) (ha : PolyTime asmW) : PolyTime (x2SWOf asmW) := by
  have hb : PolyTime (fun w => firstWord (secondWord w)) := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  have hx : PolyTime (fun w => asmW (pairWords (firstWord w) (secondWord (secondWord w)))) :=
    polyTime_comp (g:=asmW) ha (pairWith_polyTime _ _ firstWord_polyTime
      (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime))
  exact RegisteredBooleanWords.combine_polyTime _ _ _
    (polyTime_comp (g:=MeshCheck.parseOkW) MeshCheck.parseOkW_polyTime hb)
    (RegisteredBooleanWords.combine_polyTime _ _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime hx)
      (polyTime_comp (g:=allWith asmTestS) (allWith_polyTime _ asmTestS_polyTime)
        (pairWith_polyTime _ _
          (pairWith_polyTime _ _
            (polyTime_comp (g:=faceWordsW) faceWordsW_polyTime
              (polyTime_comp (g:=HullPipeline.listsOf) HullPipeline.listsOf_polyTime hb))
            (polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=edgeWordsOfBits) edgeWordsOfBits_polyTime hb)))
          (polyTime_comp (g:=secondWord) secondWord_polyTime hx))))

theorem strong_check_out_of_range (m : MaskAdapter.Mesh) (A : List Nat) (R : List (Nat × Nat)) (a : Nat)
    (ha : a∈A) (hge : m.faces.length≤a) :
    StrongTarget.check (viewMeshA m A R).1 (viewMeshA m A R).2=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have := StrongTarget.check_weak _ _ h
  rw [check_out_of_range m A R a ha hge] at this
  exact Bool.false_ne_true this

theorem asmTestS_spec (m : MaskAdapter.Mesh) (fws : List Word) (hf : PairOverlap.Rel2 RepFace fws m.faces)
    (d : List Nat × List (Nat × Nat)) :
    (asmTestS (pairWords (pairWords (encodeList fws) (encodeList (m.edges.map edgeWordOf))) (encD d))).headD false=
      StrongTarget.check (viewMeshA m d.1 d.2).1 (viewMeshA m d.1 d.2).2 := by
  have hl : fws.length=m.faces.length := LayoutTools.Rel2.length_eq hf
  have hrange : (allWith inRangeW (pairWords (ctr fws.length) (encodeList (d.1.map ctr)))).headD false=
      d.1.all (fun a => decide (a<m.faces.length)) := by
    rw [allWith_spec, List.all_map]
    simp only [List.headD_cons, Function.comp_def, inRangeW, firstWord_pair, secondWord_pair, lenLE_pair,
      Complexity.pairWords_length, List.length_nil, ctr_length, hl]
    apply List.all_congr rfl; intro a; simp; omega
  simp only [asmTestS, RegisteredBooleanWords.combine_spec, firstWord_pair, secondWord_pair, countW_spec, encD,
    List.headD_cons]
  rw [hrange]
  by_cases hA : ∀ a, a∈d.1 → a<m.faces.length
  · have hall : d.1.all (fun a => decide (a<m.faces.length))=true := List.all_eq_true.mpr (fun a ha => by simp [hA a ha])
    rw [hall, Bool.true_and]
    have := viewSW_spec m fws d.1 d.2 hf hA
    simp only [viewInput] at this
    rw [this]; rfl
  · have hall : d.1.all (fun a => decide (a<m.faces.length))=false := by
      apply Bool.eq_false_iff.mpr; intro h; apply hA; intro a ha; simpa using List.all_eq_true.mp h a ha
    rw [hall, Bool.false_and]
    apply Eq.symm
    apply Classical.byContradiction
    intro hne
    apply hA
    intro a ha
    apply Classical.byContradiction
    intro hlt
    exact hne (strong_check_out_of_range m d.1 d.2 a ha (by omega))

theorem x2SWOf_meaning (asmW : W → W)
    (hasm : ∀ x e, asmW (pairWords x e)=asmWordOf (asmData (srcN x) e)) (x bits e : W) :
    (x2SWOf asmW (pairWords x (pairWords bits e))).headD false=
      (match BinaryTarget.parseMesh bits with | some m => x2Plus m (srcN x) e | none => false) := by
  simp only [x2SWOf, RegisteredBooleanWords.combine_spec, firstWord_pair, secondWord_pair, List.headD_cons, hasm]
  have hp := MeshCheck.hparse_discharged bits
  cases hm : BinaryTarget.parseMesh bits with
  | none => rw [hm] at hp; simp only [Option.isSome_none] at hp; rw [hp]; rfl
  | some m =>
    rw [hm] at hp
    simp only [Option.isSome_some] at hp
    rw [hp, Bool.true_and]
    show _=x2Plus m (srcN x) e
    unfold x2Plus
    obtain ⟨fws, hF, hrel⟩ := parsed_faces bits m hm
    rw [hF, edges_of_parseMesh bits m hm, secondWord_pair]
    cases asmData (srcN x) e with
    | none => simp [asmWordOf]
    | some l =>
      simp only [asmWordOf, firstWord_pair, secondWord_pair, List.headD_cons, Bool.true_and, allWith_spec,
        List.all_map, Function.comp_def]
      apply List.all_congr rfl
      intro d
      exact asmTestS_spec m fws hrel d

/-! ### The strong exterior decider -/

/-- Strong analogue of EXT's `accP`: X1 and X2⁺ on the parsed body. -/
def accPS (x1 : W → W → Bool) (bodyW : W → W) (x e : W) : Bool :=
  x1 x e && (match BinaryTarget.parseMesh (bodyW x) with | some m => x2Plus m (srcN x) e | none => false)

/-- NG on the parsed body. -/
def ngB (bodyW : W → W) (x e : W) : Bool :=
  match BinaryTarget.parseMesh (bodyW x) with | some m => ng m (srcN x) e | none => false

/-- **The registered strong exterior decider** (`X1`, `X2⁺`, `decode`), built with EXT's combinator. -/
def extWSOf (x1W asmW bodyW : W → W) : W → W := extWOfP x1W (x2SWOf asmW) bodyW

theorem extWSOf_polyTime (x1W asmW bodyW : W → W) (h1 : PolyTime x1W) (ha : PolyTime asmW)
    (hb : PolyTime bodyW) : PolyTime (extWSOf x1W asmW bodyW) :=
  extWOfP_polyTime x1W (x2SWOf asmW) bodyW h1 (x2SWOf_polyTime asmW ha) hb

theorem extWSOf_decodes (x1W asmW bodyW : W → W) :
    ConvexUnfolding.SectionI.Interface.ExtDecodes (extWSOf x1W asmW bodyW) :=
  extWOfP_decodes x1W (x2SWOf asmW) bodyW

/-- **Meaning of `extWS`** (parallel to EXT's `extWOf_asm_meaning`). -/
theorem extWSOf_meaning (x1 : W → W → Bool) (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=asmWordOf (asmData (srcN x) e)) :
    ∀ x src e, BinarySource.parse x=some src →
      ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWSOf x1W asmW bodyW) x e=
        (ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e && accPS x1 bodyW x e) := by
  intro x src e hp
  have hN : 1≤srcN x := by
    rw [srcN_of_parse hp]; exact ConvexUnfolding.SectionH.CountingExterior.ExteriorCount.nSrc_pos x src hp
  rw [extWSOf, extAccOf_extWOfP, decode_indep _ hN, h1, x2SWOf_meaning asmW hasm]
  simp [accPS, Bool.and_assoc]

/-- **Strong acceptance = weak acceptance ∧ NG**, for EXT's registered weak decider. -/
theorem extAccOf_strong_eq (x1W asmW bodyW : W → W)
    (hasm : ∀ x e, asmW (pairWords x e)=asmWordOf (asmData (srcN x) e)) (x e : W) :
    ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWSOf x1W asmW bodyW) x e=
      (ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWOfP x1W (x2WOf asmW) bodyW) x e &&
        ngB bodyW x e) := by
  rw [extWSOf, extAccOf_extWOfP, extAccOf_extWOfP, x2SWOf_meaning asmW hasm, x2WOf_meaning asmW hasm]
  unfold ngB
  cases BinaryTarget.parseMesh (bodyW x) with
  | none => simp
  | some m =>
    simp only [x2Plus_eq]
    simp only [Bool.and_assoc]

theorem extAccOf_strong_weak (x1W asmW bodyW : W → W)
    (hasm : ∀ x e, asmW (pairWords x e)=asmWordOf (asmData (srcN x) e)) (x e : W)
    (h : ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWSOf x1W asmW bodyW) x e=true) :
    ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWOfP x1W (x2WOf asmW) bodyW) x e=true := by
  rw [extAccOf_strong_eq x1W asmW bodyW hasm, Bool.and_eq_true] at h; exact h.1

end ConvexUnfolding.SectionI.Strong.Exterior
