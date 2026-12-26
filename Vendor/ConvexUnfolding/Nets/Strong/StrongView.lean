module

public import ConvexUnfolding.Nets.Exterior.ViewExtract
public import ConvexUnfolding.Nets.Exterior.X2Program
public import ConvexUnfolding.Nets.Strong.StrongLayoutW
public import ConvexUnfolding.Nets.Strong.StrongTarget

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A registered `StrongTarget.check` on a represented mesh and on an assembly view

Module `ConvexUnfolding.Nets.Strong.StrongView`,
namespace `ConvexUnfolding.SectionI.Strong.StrongView`.

EXT's `ViewCheck.maskCheckW` composes the stage programs with the weak record
checker `TreeCheck.checkW`; EXT's `ViewExtract.viewW` runs it on the open view mesh of one
assembly. Here the record checker is replaced by SL's registered strong record checker
`StrongLayoutW.checkSW` (`= TreeCheck.checkW && strongLayoutW`), everything else is reused
unchanged:

* `maskCheckSW`, `maskCheckSW_polyTime` (all inputs), `maskCheckSW_spec`:
  `Rel2 RepFace fws m.faces → maskCheckSW (…) = [StrongTarget.check m mask]`;
* `viewSW`, `viewSW_polyTime` (all inputs), `viewSW_spec`: under `Rel2 RepFace fws m.faces`
  and `∀ a ∈ A, a < m.faces.length`,
  `viewSW (viewInput fws m A R) = [StrongTarget.check (viewMeshA m A R).1 (viewMeshA m A R).2]`.

Nothing geometric is proved here; these are program-meaning statements only.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.StrongView

open Complexity
open ConvexUnfolding.SectionE ConvexUnfolding.SectionG
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeRecords (ctr edgeWordOf)
open ConvexUnfolding.SectionG.RouteTraversal (visitWord traversalW traversalW_polyTime traversalW_spec
  countW countW_polyTime countW_spec visitAt_eq)
open ConvexUnfolding.SectionG.RouteCheck (routeCheckW routeCheckW_polyTime routeCheckW_spec)
open ConvexUnfolding.SectionG.MeshCheck (checkMeshW checkMeshW_polyTime checkMeshW_spec)
open ConvexUnfolding.SectionG.MeshRecords (recWordsW recWordsW_polyTime recOf recOf_length records_rep RepFace
  cmapW cmapW_spec cmapW_polyTime nth_le)
open ConvexUnfolding.SectionI.ExteriorTest.ViewCheck (rtIn treeIn rtIn_polyTime)
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract
open ConvexUnfolding.SectionI.Strong.StrongLayoutW (checkSW checkSW_polyTime checkSW_spec)

/-- **Registered `StrongTarget.check`** on `pairWords faces (pairWords edges mask)`. -/
def maskCheckSW : Word → Word :=
  RegisteredBooleanWords.combine (fun a b => a && b)
    (fun w => checkMeshW (pairWords (firstWord w) (firstWord (secondWord w))))
    (RegisteredBooleanWords.combine (fun a b => a && b) (fun w => routeCheckW (rtIn w))
      (fun w => checkSW (treeIn w)))

theorem maskCheckSW_polyTime : PolyTime maskCheckSW :=
  RegisteredBooleanWords.combine_polyTime _ _ _
    (polyTime_comp (g:=checkMeshW) checkMeshW_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)))
    (RegisteredBooleanWords.combine_polyTime _ _ _
      (polyTime_comp (g:=routeCheckW) routeCheckW_polyTime rtIn_polyTime)
      (polyTime_comp (g:=checkSW) checkSW_polyTime
        (polyTime_comp (g:=recWordsW) recWordsW_polyTime
          (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=traversalW) traversalW_polyTime rtIn_polyTime)))))

theorem maskCheckSW_spec (m : MaskAdapter.Mesh) (fws : List Word) (mask : Word)
    (hf : PairOverlap.Rel2 RepFace fws m.faces) :
    maskCheckSW (pairWords (encodeList fws) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))=
      [Strong.StrongTarget.check m mask] := by
  have hl : fws.length=m.faces.length := LayoutTools.Rel2.length_eq hf
  have hrt : rtIn (pairWords (encodeList fws) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))=
      pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf)) mask) := by
    simp [rtIn, countW_spec, hl]
  unfold maskCheckSW
  rw [RegisteredBooleanWords.combine_spec, RegisteredBooleanWords.combine_spec]
  simp only [firstWord_pair, secondWord_pair, hrt, checkMeshW_spec m fws hf, routeCheckW_spec m mask,
    List.headD_cons, Strong.StrongTarget.check]
  cases hm : MaskAdapter.checkMesh m
  · simp
  cases hr : MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)
  · simp
  have hvalid := (MaskAdapter.checkRoute_correct m mask _).mp hr
  have hsrc : ∀ v, v∈MaskAdapter.traversal m mask → v.source<m.faces.length := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := (hvalid.2.2.2.2.2.2.1 i hi).1
    rwa [visitAt_eq _ i hi] at this
  have htr := traversalW_spec m mask
  have hrec : treeIn (pairWords (encodeList fws) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))=
      encodeList ((MaskAdapter.traversal m mask).map (fun v => recOf (pairWords (encodeList fws) (visitWord v)))) := by
    simp only [treeIn, firstWord_pair, hrt, htr, recWordsW]
    rw [cmapW_spec _ _ _ _ (fun x _ => recOf_length _), List.map_map]
    rfl
  rw [hrec, checkSW_spec _ _ (records_rep m fws hf _ hsrc)]
  simp

/-- **Registered strong check of one assembly view** (EXT's extraction, SL's strong checker). -/
def viewSW (w : Word) : Word := maskCheckSW (pairWords (facesOut w) (pairWords (edgesOut w) (masksOut w)))

theorem viewSW_polyTime : PolyTime viewSW := by
  have hc : PolyTime ctxOf := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
  have hE : PolyTime (fun w => firstWord (secondWord w)) := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  have hF : PolyTime facesOut :=
    polyTime_comp (g:=cmapW (fun v => nthWord v) (fun v => firstWord v))
      (cmapW_polyTime _ _ nthWord_polyTime firstWord_polyTime 1 0 0 (fun c x => by simp))
      (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime hc))
  have hEd : PolyTime edgesOut :=
    polyTime_comp (g:=flatW) flatW_polyTime (polyTime_comp (g:=cmapW edgePart bndE)
      (cmapW_polyTime _ _ edgePart_polyTime bndE_polyTime 16 3 11 bndE_len) (pairWith_polyTime _ _ hc hE))
  have hM : PolyTime masksOut :=
    polyTime_comp (g:=flatW) flatW_polyTime (polyTime_comp (g:=cmapW maskPart bndE)
      (cmapW_polyTime _ _ maskPart_polyTime bndE_polyTime 16 3 11 bndE_len) (pairWith_polyTime _ _ hc hE))
  exact polyTime_comp (g:=maskCheckSW) maskCheckSW_polyTime (pairWith_polyTime _ _ hF (pairWith_polyTime _ _ hEd hM))

/-- The three extracted words of a view input (EXT's `viewW_spec`, factored out). -/
theorem view_parts (m : MaskAdapter.Mesh) (fws : List Word) (A : List Nat) (R : List (Nat × Nat)) :
    facesOut (viewInput fws m A R)=encodeList (A.map (fun a => fws.getD a [])) ∧
    edgesOut (viewInput fws m A R)=encodeList ((viewMeshA m A R).1.edges.map edgeWordOf) ∧
    masksOut (viewInput fws m A R)=(viewMeshA m A R).2 := by
  have hctx : ctxOf (viewInput fws m A R)=ctxW A R := by simp [ctxOf, viewInput, ctxW]
  have hE : firstWord (secondWord (viewInput fws m A R))=encodeList (m.edges.map edgeWordOf) := by
    simp [viewInput]
  refine ⟨?_, ?_, ?_⟩
  · simp only [facesOut, viewInput, firstWord_pair, secondWord_pair]
    rw [cmapW_spec _ _ _ _ (fun x _ => by simp only [firstWord_pair]; exact nth_le _ _), List.map_map]
    congr 1; apply List.map_congr_left; intro a _; simp [nthWord_spec]
  · rw [edgesOut, hctx, hE, cmapW_spec _ _ _ _ (fun x hx => by
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp hx; exact edgePart_len A R E), List.map_map, flatW_spec]
    have : m.edges.map ((fun x => edgePart (pairWords (ctxW A R) x)) ∘ edgeWordOf)=
        m.edges.map (fun E => if edgeInA A E then pairWords (edgeWordOf (reindex A E)) [] else []) := by
      apply List.map_congr_left; intro E _; simp only [Function.comp]; exact edgePart_eq A R E
    rw [this, flatten_filter_enc]
    simp only [viewMeshA, List.map_map]; rfl
  · rw [masksOut, hctx, hE, cmapW_spec _ _ _ _ (fun x hx => by
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp hx; exact maskPart_len A R E), List.map_map, flatW_spec]
    have : m.edges.map ((fun x => maskPart (pairWords (ctxW A R) x)) ∘ edgeWordOf)=
        m.edges.map (fun E => if edgeInA A E then [isRetA R E] else []) := by
      apply List.map_congr_left; intro E _; simp only [Function.comp]; exact maskPart_eq A R E
    rw [this, flatten_filter_bit]; rfl

theorem viewSW_spec (m : MaskAdapter.Mesh) (fws : List Word) (A : List Nat) (R : List (Nat × Nat))
    (hf : PairOverlap.Rel2 RepFace fws m.faces) (hA : ∀ a, a∈A → a<m.faces.length) :
    viewSW (viewInput fws m A R)=[Strong.StrongTarget.check (viewMeshA m A R).1 (viewMeshA m A R).2] := by
  obtain ⟨h1, h2, h3⟩ := view_parts m fws A R
  rw [viewSW, h1, h2, h3]
  exact maskCheckSW_spec (viewMeshA m A R).1 _ _ (rel2_map m fws hf A hA)

end ConvexUnfolding.SectionI.Strong.StrongView
