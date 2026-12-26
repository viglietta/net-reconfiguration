module

public import ConvexUnfolding.Nets.Strong.StrongRestrict
public import ConvexUnfolding.Nets.Strong.StrongHypotheses

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `NGForwardSpec` (prose Lemma 3.2 "only if") reduced to assembly combinatorics

Module `ConvexUnfolding.Nets.Strong.NGForward`,
namespace `ConvexUnfolding.SectionI.Strong.NGForward`.

Proved:

* **`subtreeConnected_of_view`**: if EXT's view `viewMeshA m A R` is weakly accepted and its
  retained edges are the `M`-retained edges inside `A` (`ViewMatches`), then `A` is connected
  through `M`-retained edges inside `A` (`SubtreeConnected`, the hypothesis of Lemma 1.12). The
  proof follows the view's own parent links.
* **`ngView_of_strong_view`**: `ngView_of_strong` without the connectivity hypothesis.
* **`ngForward_of_matches`**: SL2's strong-only hypothesis `Hyp.NGForwardSpec mesh bodyW` follows
  from
  - EXT's `h1`, `hasm`, the contract's `hParse` (`bodyW x` parses to `mesh x`) and FIB's weak
    `UaForwardSpec` for EXT's weak decider (these give the weak X2 on the forward mask, hence
    weak acceptance of every assembly view, through `Ext.extWOf_asm_meaning` and
    `Ext.x2_eq_asm`);
  - `CornersDistinct (mesh x)` (polytope facets have distinct corner points);
  - **`AsmMatchSpec`** (new, purely combinatorial): for a decoded `e`, a padded solution, routing
    bits, and a weakly accepted forward mask `M`, every assembly `(A, R)` in `Ext.asmData` has
    `A` duplicate-free, inside the mesh, and `ViewMatches (mesh x) M A R` (the view's retained
    pairs are exactly the `M`-retained edges with both faces in `A`).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.NGForward

open Complexity
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib (UaForwardSpec)
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI.Strong.LemmaP (CornersDistinct)
open ConvexUnfolding.SectionI.Strong.SubtreeGlue
open ConvexUnfolding.SectionI.Strong.Restrict
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA edgeInA isRetA reindex)

/-- **Connectivity of an assembly from its weakly accepted view.** -/
theorem subtreeConnected_of_view (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hwv : MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2=true)
    (hA : ∀ a, a∈A → a<m.faces.length) (hvm : ViewMatches m M A R) :
    SubtreeConnected m M (fun h => A.contains h) := by
  obtain ⟨hmv, hr', _⟩ := (check_correct (K:=Rat) _ _).mp hwv
  generalize traversal (viewMeshA m A R).1 (viewMeshA m A R).2 = r' at hr'
  have hvl := view_faces_length m A R
  have hApos : 0<A.length := by rw [← hvl]; exact hmv.1
  have hidx : ∀ x, x∈A → A.getD (A.idxOf x) 0=x := fun x hx => by
    rw [getD_lt A _ (List.idxOf_lt_length_of_mem hx)]; exact List.getElem_idxOf _
  have hsrc0 : (visitAt r' 0).source=0 := hr'.2.2.2.1
  have key : ∀ b v, v<b → v<r'.length →
      ReachIn m M (fun h => A.contains h) (A.getD 0 0) (A.getD (visitAt r' v).source 0) := by
    intro b
    induction b with
    | zero => intro v h; omega
    | succ b ih =>
      intro v hv hvl'
      by_cases h0 : v=0
      · subst h0; rw [hsrc0]; exact ReachIn.refl
      · have hlink := hr'.2.2.2.2.2.2.2.2.1 v (by omega) hvl'
        have hpv : (visitAt r' v).parent<v := hlink.1
        have hke : (visitAt r' v).edge<(viewMeshA m A R).1.edges.length := hlink.2.1
        have hkm : (viewMeshA m A R).2.getD (visitAt r' v).edge false=true := hlink.2.2.1
        have hcor := hlink.2.2.2
        have ihp := ih (visitAt r' v).parent (by omega) (by omega)
        obtain ⟨ei, hei, hin, hek, hmk⟩ := view_edge m A R _ hke
        rw [hmk, hvm ei hei hin] at hkm
        have hin' := hin
        simp only [edgeInA, Bool.and_eq_true, List.contains_iff_mem] at hin'
        rw [hek] at hcor
        rcases hcor with ⟨c0, c1, _⟩ | ⟨c0, c1, _⟩
        · have e0 : A.getD (visitAt r' (visitAt r' v).parent).source 0=(edgeAt m ei).face0 := by
            rw [← c0]; exact hidx _ hin'.1
          have e1 : A.getD (visitAt r' v).source 0=(edgeAt m ei).face1 := by
            rw [← c1]; exact hidx _ hin'.2
          rw [e0] at ihp
          rw [e1]
          exact ReachIn.step ei ihp hei hkm (Or.inl ⟨rfl, rfl⟩) (by simp [hin'.1]) (by simp [hin'.2])
        · have e0 : A.getD (visitAt r' (visitAt r' v).parent).source 0=(edgeAt m ei).face1 := by
            rw [← c0]; exact hidx _ hin'.2
          have e1 : A.getD (visitAt r' v).source 0=(edgeAt m ei).face0 := by
            rw [← c1]; exact hidx _ hin'.1
          rw [e0] at ihp
          rw [e1]
          exact ReachIn.step ei ihp hei hkm (Or.inr ⟨rfl, rfl⟩) (by simp [hin'.2]) (by simp [hin'.1])
  have h0A : A.getD 0 0∈A := by rw [getD_lt A 0 hApos]; exact List.getElem_mem hApos
  refine ⟨A.getD 0 0, hA _ h0A, List.contains_iff_mem.mpr h0A, fun y _ hyX => ?_⟩
  have hy : y∈A := by simpa using hyX
  have hi := List.idxOf_lt_length_of_mem hy
  obtain ⟨hsl, hss⟩ := hr'.2.2.2.2.2.2.2.1 (A.idxOf y) (by rw [hvl]; exact hi)
  have := key _ _ (Nat.lt_succ_self _) hsl
  rw [hss, hidx y hy] at this
  exact this

/-- **NG on one assembly view from strong acceptance of the full mesh**, connectivity derived. -/
theorem ngView_of_strong_view (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hs : StrongTarget.check m M=true) (hcd : CornersDistinct m)
    (hwv : MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2=true)
    (hnd : A.Nodup) (hA : ∀ a, a∈A → a<m.faces.length) (hvm : ViewMatches m M A R) :
    Exterior.ngView m A R=true :=
  ngView_of_strong m M A R hs hcd hwv hnd hA hvm (subtreeConnected_of_view m M A R hwv hA hvm)

/-- The forward mask. -/
abbrev fwd (mesh : W → Mesh) (x e σ β : W) : List Bool :=
  glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β)

/-- **The assembly combinatorics needed by Lemma 3.2 "only if"** (new; EXT/FIB domain): every
assembly of a decoded exterior is duplicate-free, inside the mesh, and its retained pairs are
exactly the forward-mask-retained edges inside it, whenever the forward mask is weakly
accepted. -/
def AsmMatchSpec (mesh : W → Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W,
    ExteriorDecode.decode (srcN x) e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    MaskAdapter.check (mesh x) (fwd mesh x e σ β)=true →
    ∀ l, Ext.asmData (srcN x) e=some l → ∀ d, d∈l →
      d.1.Nodup ∧ (∀ a, a∈d.1 → a<(mesh x).faces.length) ∧ ViewMatches (mesh x) (fwd mesh x e σ β) d.1 d.2

/-- **`NGForwardSpec` from the weak U(a), `CornersDistinct` and the assembly combinatorics.** -/
theorem ngForward_of_matches (mesh : W → Mesh) (x1 : W → W → Bool) (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (bodyW x)=some (mesh x))
    (hUaF : UaForwardSpec mesh (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hcd : ∀x src, BinarySource.parse x=some src → CornersDistinct (mesh x))
    (hM : AsmMatchSpec mesh) :
    Hyp.NGForwardSpec mesh bodyW := by
  intro x src hp e σ β hd hσ hT hβ hs
  have hw : MaskAdapter.check (mesh x) (fwd mesh x e σ β)=true := StrongTarget.check_weak _ _ hs
  have hacc := hUaF x src hp e σ β hd hσ hT hβ hw
  rw [Ext.extWOf_asm_meaning x1 x1W asmW bodyW h1 hasm x src e hp, Bool.and_eq_true] at hacc
  have hx2 := hacc.2
  unfold Ext.accP at hx2
  rw [hParse x src hp, Bool.and_eq_true] at hx2
  have hx2' := hx2.2
  simp only at hx2'
  rw [Ext.x2_eq_asm] at hx2'
  unfold Exterior.ngB Exterior.ng
  rw [hParse x src hp]
  simp only
  cases hl : Ext.asmData (srcN x) e with
  | none => rw [hl] at hx2'; exact Bool.noConfusion hx2'
  | some l =>
    rw [hl] at hx2'
    simp only [List.all_eq_true] at hx2' ⊢
    intro d hdl
    obtain ⟨hnd, hA, hvm⟩ := hM x src hp e σ β hd hσ hT hβ hw l hl d hdl
    exact ngView_of_strong_view (mesh x) _ d.1 d.2 hs (hcd x src hp) (hx2' d hdl) hnd hA hvm

end ConvexUnfolding.SectionI.Strong.NGForward
