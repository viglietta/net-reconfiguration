module

public import ConvexUnfolding.Nets.Fibers.FwdUb
public import ConvexUnfolding.Nets.Fibers.FwdTri
public import ConvexUnfolding.Nets.Fibers.CutTT5

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# U(a), U(b) on forward masks in the checker's tree indexing, with a concrete face classification

**Why a second form.** `FwdA.TData` (used by `FwdA.TFwdSpec`, `FwdA.Lemma72RejSpec` and all of
`FwdB`'s hypotheses) is mesh-indexed: it asks for a `MaskUnfolding` `X` in the mesh's corner
order with `Counterclockwise (X f)` for every mesh face. This module restates the forward forms in
the tree indexing of TT's Corollary T (`F = CT.trF m mask`, TT's `Unfolding (CT.trIn m mask)`),
as FIB4b's `CT.DevData`/`CT.DevData5` do, and allows a per-face corner reordering:
* `TData2 m mask X Lay V Adm C Γ`: some `Unfolding (CT.trIn m mask) X0`, a corner reordering `X` of
  it (same open triangles), `CorTF (trF m mask) X Lay V Adm C Γ`, `X`, `Lay` counterclockwise,
  `U3`, `P3` admissible;
* `tData2_of_devData`: **FIB4b's/TT's `CT.DevData` (any threshold, e.g. `CT.C5`) gives `TData2`**
  with `Adm = AdmW Bw`, once `3 ≤ Bw` and each developed face has the orientation sign of its layout
  face (reorder corners by `(0,2,1)` where the layout face is clockwise; `CP.corTF_pt`).

**Face classification (AMB §7.1).** `refOf H x f` is the reference index (in `fullFaces N`) of mesh
face `f` (CANB's renumbering `σ` of `facesRealise_of_perm`); `isSrcOf` = "not in `Ext.fixedL N`";
`asmOf H x e f` = the part of `x2`'s `ufTreeParts … (retainedPairs N e)` containing `refOf f`
(`false` = the part of face 0), `none` off `fixedL`. `kindsOK2_con`: **`KindsOK` holds for this
classification** (non-strip faces are exactly `fixedL`). The classification depends on `e` (the
retained exterior labels), hence `asm : W → W → Nat → Option Bool`; on tree faces it is read through
`mfOf m mask i` (the mesh face of tree face `i`).

Proved (only `propext`, `Classical.choice`, `Quot.sound`):
* `check_of_tree`: for a decoded exterior, a pairwise interior-disjoint tree unfolding of the
  forward mask makes `MaskAdapter.check` accept; `check_false_of_tData2`: an overlap rejects;
* `uaForward2_of_lemmas`: `Fib.UaForwardSpec` from `ExtMeaning`, `ParseSpec`, `Class1FwdSpec`,
  `TFwdSpec2`, `Lemma72RejSpec2` (TriSAT is now proved, `FwdT.triSAT`, and no longer a hypothesis);
* `pairwise2_of_lemmas`, `ubForward2_of_lemmas`: `Fib.UbForwardSpec (meshCon H) extW` from the
  tree-indexed U(b) hypotheses (`Class1DisjSpec2`, `Lemma72CertSpec2`, `Lemma73Spec2`, `Lemma74Spec2`,
  `R1StarSpec2`, `FanDisjSpec2`), `KindsOK2`, `TFwdSpec2`, with the concrete classification allowed.

The global geometric NP/#P classification is **not**
proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdB2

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
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdC
open ConvexUnfolding.SectionI.Fib.FwdA ConvexUnfolding.SectionI.Fib.FwdB
open ConvexUnfolding.SectionI.Fib.CT ConvexUnfolding.SectionI.Fib.CP

/-! ## 1. The face classification -/

/-- Reference index (in `fullFaces N`) of mesh face `f` of CON's body (CANB's renumbering `σ`,
`facesRealise_of_perm`). -/
def refOf (H : W → Nat) (x : W) (f : Nat) : Nat :=
  ((ExteriorMesh.fullFaces (srcN x)).map Con.sortLabel).idxOf
    ((BinaryTarget.faceLabels (Con.bodyData H x)).getD f ⟨0, 0, 0⟩)

/-- Source faces: mesh faces whose reference face is not one of `x2`'s fixed faces. -/
def isSrcOf (H : W → Nat) (x : W) (f : Nat) : Bool := !(Ext.fixedL (srcN x)).contains (refOf H x f)

/-- The fixed assembly of a mesh face (AMB §7.1): `x2`'s part containing it (`false` = the part of
face 0, `true` = the other part); `none` for source (strip) faces. -/
def asmOf (H : W → Nat) (x e : W) (f : Nat) : Option Bool :=
  if (Ext.fixedL (srcN x)).contains (refOf H x f) then
    some (match ExteriorTest.UnionFind.ufTreeParts (Ext.nFaces (srcN x)) (Ext.fixedL (srcN x))
        (Ext.retainedPairs (srcN x) e) with
      | some parts => ExteriorTest.UnionFind.partIdx parts (refOf H x f) !=
          ExteriorTest.UnionFind.partIdx parts 0
      | none => false)
  else none

/-- Source-free faces lie in an assembly (`asm` depending on the exterior word). -/
def KindsOK2 (mesh : W → MaskAdapter.Mesh) (asm : W → W → Nat → Option Bool) (isSrc : W → Nat → Bool) :
    Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e f, f<(mesh x).faces.length → isSrc x f=false → asm x e f≠none

/-- **`KindsOK` for the concrete classification** (non-strip faces are exactly `fixedL`). -/
theorem kindsOK2_con (H : W → Nat) : KindsOK2 (meshCon H) (asmOf H) (isSrcOf H) := by
  intro x src _ e f _ hs
  have h : (Ext.fixedL (srcN x)).contains (refOf H x f) = true := by
    unfold isSrcOf at hs; cases h' : (Ext.fixedL (srcN x)).contains (refOf H x f) <;> simp_all
  unfold asmOf
  split
  · simp
  · rename_i hn; exact absurd h hn

/-- The mesh face of tree face `i`. -/
def mfOf (m : MaskAdapter.Mesh) (mask : List Bool) (i : Nat) : Nat :=
  (MaskAdapter.visitAt (MaskAdapter.traversal m mask) i).source

/-! ## 2. Tree-indexed development data -/

/-- **Development data of a forward tree, tree indexing** (TT's `F = trF m mask`), with a corner
reordering `X` of TT's unfolding `X0`. -/
def TData2 (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Adm : Wt → Prop) (C Γ : Rat) : Prop :=
  ∃ X0 : Nat → Triangle Rat, Unfolding (trIn m mask) X0 ∧
    (∀ i, i < trF m mask → ∀ p, Interior (X i) p ↔ Interior (X0 i) p) ∧
    CorTF (trF m mask) X Lay V Adm C Γ ∧
    (∀ i, i < trF m mask → Counterclockwise (X i) ∧ Counterclockwise (Lay i)) ∧
    (∀ w ∈ U3, Adm w) ∧ (∀ w ∈ FwdK.P3, Adm w)

/-- Corner order of a face: unchanged if its layout face is counterclockwise, else `(0,2,1)`. -/
def sgnP (Lay : Nat → Triangle Rat) (i : Nat) : CP.P3 :=
  if 0 < orient (Lay i).a (Lay i).b (Lay i).c then (0, 1, 2) else (0, 2, 1)

theorem sgnP_perm (Lay : Nat → Triangle Rat) (i : Nat) : Perm3 (sgnP Lay i) := by
  unfold sgnP; split <;> decide

theorem pt_id (t : Triangle Rat) : pt t (0, 1, 2) = t := by cases t; rfl

theorem pt_swap_swap (t : Triangle Rat) : pt (pt t (0, 2, 1)) (0, 2, 1) = t := by cases t; rfl

theorem orient_pt_swap (t : Triangle Rat) :
    orient (pt t (0, 2, 1)).a (pt t (0, 2, 1)).b (pt t (0, 2, 1)).c = -orient t.a t.b t.c := by
  obtain ⟨a, b, c⟩ := t
  rw [show pt ⟨a, b, c⟩ (0, 2, 1) = ⟨a, c, b⟩ from rfl]
  show orient a c b = -orient a b c
  unfold orient; grind

theorem interior_pt_iff (t : Triangle Rat) (s : CP.P3) (hs : s = (0, 1, 2) ∨ s = (0, 2, 1)) (p : Point Rat) :
    Interior (pt t s) p ↔ Interior t p := by
  rcases hs with rfl | rfl
  · rw [pt_id]
  · refine ⟨interior_pt t _ (by decide) p, fun h => ?_⟩
    rw [← pt_swap_swap t] at h
    exact interior_pt _ _ (by decide) p h

theorem admW_P3 (Bw : Rat) (hB : 3 ≤ Bw) : ∀ w ∈ FwdK.P3, AdmW Bw w := by
  intro w hw
  simp only [FwdK.P3, List.mem_cons, List.not_mem_nil, or_false] at hw
  have m1 : (-1 : Rat).abs = 1 := by decide
  have o : (1 : Rat).abs = 1 := Rat.abs_of_nonneg (by decide)
  rcases hw with rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;> simp only [Bary, bmass, parW, H2W.e0, H2W.e1, H2W.e2] <;> grind

theorem admW_U3 (Bw : Rat) (hB : 1 ≤ Bw) : ∀ w ∈ U3, AdmW Bw w := by
  intro w hw
  simp only [U3, List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain ⟨a0, a1, a2⟩ := admW_e Bw hB
  rcases hw with rfl | rfl | rfl
  · exact a0
  · exact a1
  · exact a2

/-- **FIB4b's/TT's `CT.DevData` gives `TData2`** (any thresholds; e.g. `CT.DevData5` with `C5`), once
`3 ≤ Bw` and every developed face has the orientation sign of its layout face. -/
theorem tData2_of_devData (m : MaskAdapter.Mesh) (mask : List Bool) (X0 Lay0 : Nat → Triangle Rat)
    (V0 : Nat → Fin 3 → Point Rat) (Bw C Γ : Rat) (hD : DevData m mask X0 Lay0 V0 Bw C Γ) (hB : 3 ≤ Bw)
    (hsg : ∀ i, i < trF m mask →
      (0 < orient (X0 i).a (X0 i).b (X0 i).c ∧ 0 < orient (Lay0 i).a (Lay0 i).b (Lay0 i).c) ∨
      (orient (X0 i).a (X0 i).b (X0 i).c < 0 ∧ orient (Lay0 i).a (Lay0 i).b (Lay0 i).c < 0)) :
    TData2 m mask (pX (sgnP Lay0) X0) (pX (sgnP Lay0) Lay0) (pV (sgnP Lay0) V0) (AdmW Bw) C Γ := by
  obtain ⟨hu, hT⟩ := hD
  have hs : ∀ i, sgnP Lay0 i = (0, 1, 2) ∨ sgnP Lay0 i = (0, 2, 1) := by
    intro i; unfold sgnP; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨X0, hu, fun i _ p => interior_pt_iff (X0 i) _ (hs i) p,
    corTF_pt _ X0 Lay0 V0 (AdmW Bw) C Γ hT (sgnP Lay0) (sgnP_perm Lay0)
      (fun s w hs' h => admW_place Bw s w hs' h), ?_, admW_U3 Bw (by grind), admW_P3 Bw hB⟩
  intro i hi
  show Counterclockwise (pt (X0 i) (sgnP Lay0 i)) ∧ Counterclockwise (pt (Lay0 i) (sgnP Lay0 i))
  unfold Counterclockwise
  by_cases hL : 0 < orient (Lay0 i).a (Lay0 i).b (Lay0 i).c
  · have e : sgnP Lay0 i = (0, 1, 2) := by unfold sgnP; simp [hL]
    rw [e, pt_id, pt_id]
    rcases hsg i hi with h | h
    · exact h
    · exact absurd h.2 (by grind)
  · have e : sgnP Lay0 i = (0, 2, 1) := by unfold sgnP; simp [hL]
    rw [e, orient_pt_swap, orient_pt_swap]
    rcases hsg i hi with h | h
    · exact absurd h.2 hL
    · exact ⟨by grind, by grind⟩

/-! ## 3. Acceptance and rejection in tree indexing -/

/-- **A disjoint tree unfolding of a forward mask is accepted.** -/
theorem check_of_tree (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x=some src) (e σ β : W) (hd : ExteriorDecode.decode (srcN x) e=true)
    (hσl : σ.length=3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target)
    (hβ : β.length=(BinarySource.compileSource src).triples) (X0 : Nat → Triangle Rat)
    (hu : Unfolding (trIn (meshCon H x) (fwd (meshCon H x) x e σ β)) X0)
    (hdis : PairwiseDisjoint (trF (meshCon H x) (fwd (meshCon H x) x e σ β)) X0) :
    MaskAdapter.check (meshCon H x) (fwd (meshCon H x) x e σ β)=true := by
  have hft := forward_fullTree H hV x src hp e σ β hd hσl hσT hβ
  have hval := meshValid_con H hV x src hp
  have hL : LabelPartition (layoutOf x).nE (layoutOf x).nX (3*srcN x) (layoutOf x).extPos
      (layoutOf x).srcPos (layoutOf x).posLabel := ExteriorMesh.label_partition (srcN x)
  have hroute := (checkRoute_iff_fullTree (meshCon H x) (srcN x) (layoutOf x) hval hL
    (realises_con H hV x src hp) _ (fwd_length H x e σ β)).mpr hft
  have hr := (MaskAdapter.checkRoute_correct _ _ _).mp hroute
  have hg : MaskAdapter.Geometric (K:=Rat) (meshCon H x) (fwd (meshCon H x) x e σ β) :=
    (MaskAdapter.records_geometric_iff (K:=Rat) _ _ _ hr).mp ⟨X0, hu.1, hu.2.1, hdis⟩
  exact (check_con_iff H hV x src hp _ (fwd_length H x e σ β)).mpr ⟨hft, hg⟩

/-- **An overlap of a reordered tree development rejects.** -/
theorem check_false_of_tData2 (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Adm : Wt → Prop) (C Γ : Rat) (hD : TData2 m mask X Lay V Adm C Γ)
    (hov : OverlapWitness (trF m mask) X) : MaskAdapter.check m mask = false := by
  obtain ⟨X0, hu, hI, _⟩ := hD
  obtain ⟨i, j, p, hi, hj, hij, h1, h2⟩ := hov
  exact check_false_of_tree_overlap m mask X0 hu
    ⟨i, j, p, hi, hj, hij, (hI i hi p).mp h1, (hI j hj p).mp h2⟩

/-! ## 4. U(a), tree indexing -/

/-- **Corollary T on forward masks, tree indexing (parameter).** -/
def TFwdSpec2 (mesh : W → MaskAdapter.Mesh) (ds dr : W → Rat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    ∃X Lay V Adm C Γ, TData2 (mesh x) (fwd (mesh x) x e σ β) X Lay V Adm C Γ ∧ C<ds x ∧ Γ<dr x

/-- **AMB Lemma 7.2, rejection half, tree indexing** (as `FwdA.Lemma72RejSpec`, faces are tree
faces `i < trF m mask`). -/
def Lemma72RejSpec2 (mesh : W → MaskAdapter.Mesh) (x1 : W → W → Bool) (ds dr : W → Rat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    ∀X Lay V Adm C Γ, TData2 (mesh x) (fwd (mesh x) x e σ β) X Lay V Adm C Γ →
    x1 x e=false → ∃i j, i<trF (mesh x) (fwd (mesh x) x e σ β) ∧ j<trF (mesh x) (fwd (mesh x) x e σ β) ∧
      i≠j ∧ Rejection Lay V i j (ds x) (dr x)

theorem x1_of_accepted2 (mesh : W → MaskAdapter.Mesh) (x1 : W → W → Bool) (ds dr : W → Rat)
    (hT : TFwdSpec2 mesh ds dr) (h72 : Lemma72RejSpec2 mesh x1 ds dr)
    (x : W) (src : BinarySource.Source) (hp : BinarySource.parse x=some src) (e σ β : W)
    (hd : ExteriorDecode.decode (srcN x) e=true) (hσl : σ.length=3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target)
    (hβ : β.length=(BinarySource.compileSource src).triples)
    (hc : MaskAdapter.check (mesh x) (fwd (mesh x) x e σ β)=true) : x1 x e=true := by
  cases h1 : x1 x e with
  | true => rfl
  | false =>
    obtain ⟨X, Lay, V, Adm, C, Γ, hD, hC, hΓ⟩ := hT x src hp e σ β hd hσl hσT hβ
    obtain ⟨i, j, hi, hj, hij, hrej⟩ := h72 x src hp e σ β hd hσl hσT hβ X Lay V Adm C Γ hD h1
    obtain ⟨_, _, _, hTF, hccw, hAU, hAP⟩ := id hD
    have hov := rej_overlap _ X Lay V Adm C Γ hTF i j hi hj hij hAU hAP (ds x) (dr x) hC hΓ
      (hccw i hi).1 (hccw j hj).1 FwdT.triSAT hrej
    have := check_false_of_tData2 _ _ X Lay V Adm C Γ hD hov
    rw [hc] at this
    exact absurd this (by simp)

/-- **Prop. U(a) on forward masks, tree indexing** (TriSAT proved, not a hypothesis). -/
theorem uaForward2_of_lemmas (mesh : W → MaskAdapter.Mesh) (extW : W → W) (x1 : W → W → Bool)
    (bodyW : W → W) (ds dr : W → Rat) (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW mesh)
    (hX2 : Class1FwdSpec mesh) (hT : TFwdSpec2 mesh ds dr) (h72 : Lemma72RejSpec2 mesh x1 ds dr) :
    Fib.UaForwardSpec mesh extW := by
  intro x src hp e σ β hd hσl hσT hβ hc
  rw [acc_iff extW x1 bodyW mesh hE hP x src hp e]
  exact ⟨hd, x1_of_accepted2 mesh x1 ds dr hT h72 x src hp e σ β hd hσl hσT hβ hc,
    hX2 x src hp e σ β hd hσl hσT hβ hc⟩

/-! ## 5. U(b), tree indexing -/

/-- Quantifier prefix of the U(b) hypotheses, tree indexing. -/
def ForallFwd2 (mesh : W → MaskAdapter.Mesh) (extW : W → W)
    (P : W → W → MaskAdapter.Mesh → List Bool → (Nat → Triangle Rat) → (Nat → Triangle Rat) →
      (Nat → Fin 3 → Point Rat) → (Wt → Prop) → Prop) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extW x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    ∀X Lay V Adm C Γ, TData2 (mesh x) (fwd (mesh x) x e σ β) X Lay V Adm C Γ →
      P x e (mesh x) (fwd (mesh x) x e σ β) X Lay V Adm

/-- Classification read on tree faces. -/
def asmT (asm : W → W → Nat → Option Bool) (x e : W) (m : MaskAdapter.Mesh) (mask : List Bool) (i : Nat) :
    Option Bool := asm x e (mfOf m mask i)

def srcT (isSrc : W → Nat → Bool) (x : W) (m : MaskAdapter.Mesh) (mask : List Bool) (i : Nat) : Bool :=
  isSrc x (mfOf m mask i)

/-- Two tree faces share a spatial vertex. -/
def CommonVertexT (m : MaskAdapter.Mesh) (mask : List Bool) (i j : Nat) : Prop :=
  ∃v, SCorner v (DeterministicTreeChecker.face (trIn m mask) i) ∧
    SCorner v (DeterministicTreeChecker.face (trIn m mask) j)

/-- Tree faces joined by a tree hinge. -/
def JoinedT (m : MaskAdapter.Mesh) (mask : List Bool) (i j : Nat) : Prop :=
  (0 < j ∧ DeterministicTreeChecker.parent (trIn m mask) j = i) ∨
    (0 < i ∧ DeterministicTreeChecker.parent (trIn m mask) i = j)

def FanChainT (m : MaskAdapter.Mesh) (mask : List Bool) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => JoinedT m mask a b ∧ FanChainT m mask (b :: l)

/-- **A fan of tree faces** around a spatial vertex, consecutive faces joined by tree hinges. -/
def FanT (m : MaskAdapter.Mesh) (mask : List Bool) (i j : Nat) : Prop :=
  ∃(l : List Nat) (v : RationalArea.Q3), l.head?=some i ∧ l.getLast?=some j ∧ l.Nodup ∧
    FanChainT m mask l ∧ ∀h ∈ l, h < trF m mask ∧ SCorner v (DeterministicTreeChecker.face (trIn m mask) h)

def Class1DisjSpec2 (mesh : W → MaskAdapter.Mesh) (extW : W → W) (asm : W → W → Nat → Option Bool) : Prop :=
  ForallFwd2 mesh extW fun x e msh mask X _Lay _V _Adm =>
    Ext.x2 msh (srcN x) e=true → ∀i j, i<trF msh mask → j<trF msh mask → i≠j →
      Cls1 (asmT asm x e msh mask) i j → InteriorsDisjoint (X i) (X j)

def Lemma72CertSpec2 (mesh : W → MaskAdapter.Mesh) (extW : W → W) (x1 : W → W → Bool)
    (asm : W → W → Nat → Option Bool) (isSrc : W → Nat → Bool) (ds dr : W → Rat) : Prop :=
  ForallFwd2 mesh extW fun x e msh mask _X Lay V Adm =>
    x1 x e=true → ∀i j, i<trF msh mask → j<trF msh mask → i≠j →
      Cls2 (asmT asm x e msh mask) (srcT isSrc x msh mask) i j →
      CertAny Lay V Adm i j (ds x) (dr x) ∨ CertAny Lay V Adm j i (ds x) (dr x)

def Lemma73Spec2 (mesh : W → MaskAdapter.Mesh) (extW : W → W) (asm : W → W → Nat → Option Bool)
    (isSrc : W → Nat → Bool) (ds dr : W → Rat) : Prop :=
  ForallFwd2 mesh extW fun x e msh mask _X Lay V Adm =>
    ∀i j, i<trF msh mask → j<trF msh mask → i≠j → Cls3 (asmT asm x e msh mask) (srcT isSrc x msh mask) i j →
      ¬CommonVertexT msh mask i j → CertAny Lay V Adm i j (ds x) (dr x) ∨ CertAny Lay V Adm j i (ds x) (dr x)

def Lemma74Spec2 (mesh : W → MaskAdapter.Mesh) (extW : W → W) (isSrc : W → Nat → Bool) (ds dr : W → Rat) :
    Prop :=
  ForallFwd2 mesh extW fun x _e msh mask _X Lay V Adm =>
    ∀i j, i<trF msh mask → j<trF msh mask → i≠j → srcT isSrc x msh mask i=true →
      srcT isSrc x msh mask j=true → CommonVertexT msh mask i j →
      CertAny Lay V Adm i j (ds x) (dr x) ∨ CertAny Lay V Adm j i (ds x) (dr x) ∨ FanT msh mask i j

def R1StarSpec2 (mesh : W → MaskAdapter.Mesh) (extW : W → W) (asm : W → W → Nat → Option Bool)
    (isSrc : W → Nat → Bool) (ds dr : W → Rat) : Prop :=
  ForallFwd2 mesh extW fun x e msh mask _X Lay V Adm =>
    ∀i j, i<trF msh mask → j<trF msh mask → srcT isSrc x msh mask i=true → srcT isSrc x msh mask j=false →
      Cls3 (asmT asm x e msh mask) (srcT isSrc x msh mask) i j → CommonVertexT msh mask i j →
      CertAny Lay V Adm i j (ds x) (dr x) ∨ CertAny Lay V Adm j i (ds x) (dr x) ∨ FanT msh mask i j

/-- Fans of tree faces develop without overlap (convexity of the body). -/
def FanDisjSpec2 (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀(mask : List Bool) (X0 : Nat → Triangle Rat),
    Unfolding (trIn (mesh x) mask) X0 → ∀i j, i<trF (mesh x) mask → j<trF (mesh x) mask → i≠j →
      FanT (mesh x) mask i j → InteriorsDisjoint (X0 i) (X0 j)

/-- KindsOK on tree faces, from mesh faces: the mesh face of a tree face is a mesh face. -/
def TreeFacesOK (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀(mask : List Bool) i, i<trF (mesh x) mask →
    mfOf (mesh x) mask i<(mesh x).faces.length

theorem disjX_of_X0 (F : Nat) (X X0 : Nat → Triangle Rat) (hI : ∀ i, i < F → ∀ p, Interior (X i) p ↔ Interior (X0 i) p)
    (i j : Nat) (hi : i < F) (hj : j < F) (h : InteriorsDisjoint (X0 i) (X0 j)) : InteriorsDisjoint (X i) (X j) :=
  fun p ⟨a, b⟩ => h p ⟨(hI i hi p).mp a, (hI j hj p).mp b⟩

/-- **The class split of AMB §7.4 (b), tree indexing.** -/
theorem pairwise2_of_lemmas (mesh : W → MaskAdapter.Mesh) (extW : W → W) (x1 : W → W → Bool)
    (bodyW : W → W) (asm : W → W → Nat → Option Bool) (isSrc : W → Nat → Bool) (ds dr : W → Rat)
    (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW mesh) (hK : KindsOK2 mesh asm isSrc)
    (hTF : TreeFacesOK mesh)
    (h1 : Class1DisjSpec2 mesh extW asm) (h2 : Lemma72CertSpec2 mesh extW x1 asm isSrc ds dr)
    (h73 : Lemma73Spec2 mesh extW asm isSrc ds dr) (h74 : Lemma74Spec2 mesh extW isSrc ds dr)
    (hR1 : R1StarSpec2 mesh extW asm isSrc ds dr) (hFan : FanDisjSpec2 mesh)
    (x : W) (src : BinarySource.Source) (hp : BinarySource.parse x=some src) (e σ β : W)
    (he : extAccOf extW x e=true) (hσl : σ.length=3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target)
    (hβ : β.length=(BinarySource.compileSource src).triples)
    (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Adm : Wt → Prop)
    (C Γ : Rat) (hD : TData2 (mesh x) (fwd (mesh x) x e σ β) X Lay V Adm C Γ) (hC : C<ds x)
    (hΓ : Γ<dr x) :
    ∃ X0 : Nat → Triangle Rat, Unfolding (trIn (mesh x) (fwd (mesh x) x e σ β)) X0 ∧
      PairwiseDisjoint (trF (mesh x) (fwd (mesh x) x e σ β)) X0 := by
  obtain ⟨_, hx1, hx2⟩ := (acc_iff extW x1 bodyW mesh hE hP x src hp e).mp he
  obtain ⟨X0, hu, hI, hT, hccw, hAU, _⟩ := id hD
  refine ⟨X0, hu, ?_⟩
  have cd := fun i j hi hj (h : CertAny Lay V Adm i j (ds x) (dr x)) =>
    certAny_disjoint _ X Lay V Adm C Γ hT hAU hccw i j hi hj (ds x) (dr x) hC hΓ h
  have back : ∀ i j, i < trF (mesh x) (fwd (mesh x) x e σ β) → j < trF (mesh x) (fwd (mesh x) x e σ β) →
      InteriorsDisjoint (X i) (X j) → InteriorsDisjoint (X0 i) (X0 j) :=
    fun i j hi hj h p ⟨a, b⟩ => h p ⟨(hI i hi p).mpr a, (hI j hj p).mpr b⟩
  intro i j hi hj hij
  apply back i j hi hj
  generalize hA : asmT asm x e (mesh x) (fwd (mesh x) x e σ β) = A at *
  generalize hS : srcT isSrc x (mesh x) (fwd (mesh x) x e σ β) = S at *
  by_cases c1 : Cls1 A i j
  · exact h1 x src hp e σ β he hσl hσT hβ X Lay V Adm C Γ hD hx2 i j hi hj hij (hA ▸ c1)
  by_cases c2 : Cls2 A S i j
  · rcases h2 x src hp e σ β he hσl hσT hβ X Lay V Adm C Γ hD hx1 i j hi hj hij (hA ▸ hS ▸ c2) with h | h
    · exact cd i j hi hj h
    · exact disj_symm _ _ (cd j i hj hi h)
  have c3 : Cls3 A S i j := ⟨c1, c2⟩
  have fan : FanT (mesh x) (fwd (mesh x) x e σ β) i j → InteriorsDisjoint (X i) (X j) := fun h =>
    disjX_of_X0 _ X X0 hI i j hi hj (hFan x src hp _ X0 hu i j hi hj hij h)
  have fan' : FanT (mesh x) (fwd (mesh x) x e σ β) j i → InteriorsDisjoint (X i) (X j) := fun h =>
    disj_symm _ _ (disjX_of_X0 _ X X0 hI j i hj hi (hFan x src hp _ X0 hu j i hj hi (Ne.symm hij) h))
  by_cases cv : CommonVertexT (mesh x) (fwd (mesh x) x e σ β) i j
  · cases hsf : S i <;> cases hsg : S j
    · exfalso
      have hf' := hK x src hp e _ (hTF x src hp _ i hi) (by rw [← hsf, ← hS]; rfl)
      have hg' := hK x src hp e _ (hTF x src hp _ j hj) (by rw [← hsg, ← hS]; rfl)
      have ef : A i = asm x e (mfOf (mesh x) (fwd (mesh x) x e σ β) i) := by rw [← hA]; rfl
      have eg : A j = asm x e (mfOf (mesh x) (fwd (mesh x) x e σ β) j) := by rw [← hA]; rfl
      cases haf : A i with
      | none => exact hf' (by rw [← ef, haf])
      | some b =>
        cases hag : A j with
        | none => exact hg' (by rw [← eg, hag])
        | some b' =>
          by_cases hb : b' = b
          · exact c1 ⟨b, haf, by rw [hag, hb]⟩
          · exact c2 ⟨hsf, hsg, b, haf, by rw [hag]; cases b <;> cases b' <;> simp_all⟩
    · have c3' : Cls3 A S j i := by
        refine ⟨fun ⟨b, h1, h2⟩ => c1 ⟨b, h2, h1⟩, fun ⟨h1, h2, b, h3, h4⟩ => c2 ⟨h2, h1, !b, h4, ?_⟩⟩
        rw [h3, Bool.not_not]
      have cv' : CommonVertexT (mesh x) (fwd (mesh x) x e σ β) j i := by
        obtain ⟨v, h1, h2⟩ := cv; exact ⟨v, h2, h1⟩
      rcases hR1 x src hp e σ β he hσl hσT hβ X Lay V Adm C Γ hD j i hj hi (hS ▸ hsg) (hS ▸ hsf)
        (hA ▸ hS ▸ c3') cv' with h | h | h
      · exact disj_symm _ _ (cd j i hj hi h)
      · exact cd i j hi hj h
      · exact fan' h
    · rcases hR1 x src hp e σ β he hσl hσT hβ X Lay V Adm C Γ hD i j hi hj (hS ▸ hsf) (hS ▸ hsg)
        (hA ▸ hS ▸ c3) cv with h | h | h
      · exact cd i j hi hj h
      · exact disj_symm _ _ (cd j i hj hi h)
      · exact fan h
    · rcases h74 x src hp e σ β he hσl hσT hβ X Lay V Adm C Γ hD i j hi hj hij (hS ▸ hsf) (hS ▸ hsg) cv
        with h | h | h
      · exact cd i j hi hj h
      · exact disj_symm _ _ (cd j i hj hi h)
      · exact fan h
  · rcases h73 x src hp e σ β he hσl hσT hβ X Lay V Adm C Γ hD i j hi hj hij (hA ▸ hS ▸ c3) cv with h | h
    · exact cd i j hi hj h
    · exact disj_symm _ _ (cd j i hj hi h)

/-- **Prop. U(b) on forward masks for CON's body, tree indexing**, every coefficient height `H`. -/
theorem ubForward2_of_lemmas (H : W → Nat) (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W)
    (asm : W → W → Nat → Option Bool) (isSrc : W → Nat → Bool) (ds dr : W → Rat)
    (hV : TheoremVSpec (Con.bodyData H)) (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW (meshCon H))
    (hT : TFwdSpec2 (meshCon H) ds dr) (hK : KindsOK2 (meshCon H) asm isSrc) (hTF : TreeFacesOK (meshCon H))
    (h1 : Class1DisjSpec2 (meshCon H) extW asm) (h2 : Lemma72CertSpec2 (meshCon H) extW x1 asm isSrc ds dr)
    (h73 : Lemma73Spec2 (meshCon H) extW asm isSrc ds dr) (h74 : Lemma74Spec2 (meshCon H) extW isSrc ds dr)
    (hR1 : R1StarSpec2 (meshCon H) extW asm isSrc ds dr) (hFan : FanDisjSpec2 (meshCon H)) :
    Fib.UbForwardSpec (meshCon H) extW := by
  intro x src hp e σ β he hσl hσT hβ
  have hd := extDecodes_of_meaning extW x1 bodyW hE x src hp e he
  obtain ⟨X, Lay, V, Adm, C, Γ, hD, hC, hΓ⟩ := hT x src hp e σ β hd hσl hσT hβ
  obtain ⟨X0, hu, hdis⟩ := pairwise2_of_lemmas (meshCon H) extW x1 bodyW asm isSrc ds dr hE hP hK hTF h1 h2
    h73 h74 hR1 hFan x src hp e σ β he hσl hσT hβ X Lay V Adm C Γ hD hC hΓ
  exact check_of_tree H hV x src hp e σ β hd hσl hσT hβ X0 hu hdis

/-- The same with the concrete classification (`asmOf`, `isSrcOf`; `KindsOK2` discharged). -/
theorem ubForward2_con (H : W → Nat) (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W) (ds dr : W → Rat)
    (hV : TheoremVSpec (Con.bodyData H)) (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW (meshCon H))
    (hT : TFwdSpec2 (meshCon H) ds dr) (hTF : TreeFacesOK (meshCon H))
    (h1 : Class1DisjSpec2 (meshCon H) extW (asmOf H))
    (h2 : Lemma72CertSpec2 (meshCon H) extW x1 (asmOf H) (isSrcOf H) ds dr)
    (h73 : Lemma73Spec2 (meshCon H) extW (asmOf H) (isSrcOf H) ds dr)
    (h74 : Lemma74Spec2 (meshCon H) extW (isSrcOf H) ds dr)
    (hR1 : R1StarSpec2 (meshCon H) extW (asmOf H) (isSrcOf H) ds dr) (hFan : FanDisjSpec2 (meshCon H)) :
    Fib.UbForwardSpec (meshCon H) extW :=
  ubForward2_of_lemmas H extW x1 bodyW (asmOf H) (isSrcOf H) ds dr hV hE hP hT (kindsOK2_con H) hTF
    h1 h2 h73 h74 hR1 hFan

end ConvexUnfolding.SectionI.Fib.FwdB2
