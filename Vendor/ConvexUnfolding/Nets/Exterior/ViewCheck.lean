module

public import ConvexUnfolding.Machines.Verifier.MeshRecords
public import ConvexUnfolding.Machines.Verifier.TreeCheck
public import ConvexUnfolding.Machines.Verifier.RouteCheck
public import ConvexUnfolding.Machines.Verifier.MeshCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A registered `MaskAdapter.check` on a represented mesh

The verifier runs `MaskAdapter.check` only on a
mesh parsed from target bits. For test X2 the check must run on the open view mesh of an
assembly. `maskCheckW` composes the stage programs (`MeshCheck.checkMeshW`,
`RouteCheck.routeCheckW`, `RouteTraversal.traversalW`, `MeshRecords.recWordsW`,
`TreeCheck.checkW`) on the input `pairWords (encodeList fws) (pairWords (encodeList
(m.edges.map edgeWordOf)) mask)`:

* `maskCheckW_polyTime : PolyTime maskCheckW` (all inputs);
* `maskCheckW_spec : Rel2 RepFace fws m.faces → maskCheckW (…) = [MaskAdapter.check m mask]`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.ExteriorTest.ViewCheck

open Complexity
open ConvexUnfolding.SectionE ConvexUnfolding.SectionG
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeRecords (ctr edgeWordOf)
open ConvexUnfolding.SectionG.RouteTraversal (visitWord traversalW traversalW_polyTime traversalW_spec
  countW countW_polyTime countW_spec visitAt_eq)
open ConvexUnfolding.SectionG.RouteCheck (routeCheckW routeCheckW_polyTime routeCheckW_spec)
open ConvexUnfolding.SectionG.MeshCheck (checkMeshW checkMeshW_polyTime checkMeshW_spec)
open ConvexUnfolding.SectionG.MeshRecords (recWordsW recWordsW_polyTime recOf recOf_length records_rep RepFace
  cmapW_spec)
open ConvexUnfolding.SectionG.TreeCheck (checkW checkW_polyTime checkW_spec)

/-- Route-stage input built from the face list and the edge/mask part. -/
def rtIn (w : Word) : Word := pairWords (countW (firstWord w)) (secondWord w)

def treeIn (w : Word) : Word := recWordsW (pairWords (firstWord w) (traversalW (rtIn w)))

/-- **Registered `MaskAdapter.check`** on `pairWords faces (pairWords edges mask)`. -/
def maskCheckW : Word → Word :=
  RegisteredBooleanWords.combine (fun a b => a && b)
    (fun w => checkMeshW (pairWords (firstWord w) (firstWord (secondWord w))))
    (RegisteredBooleanWords.combine (fun a b => a && b) (fun w => routeCheckW (rtIn w))
      (fun w => checkW (treeIn w)))

theorem rtIn_polyTime : PolyTime rtIn :=
  pairWith_polyTime _ _ (polyTime_comp (g:=countW) countW_polyTime firstWord_polyTime) secondWord_polyTime

theorem maskCheckW_polyTime : PolyTime maskCheckW :=
  RegisteredBooleanWords.combine_polyTime _ _ _
    (polyTime_comp (g:=checkMeshW) checkMeshW_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)))
    (RegisteredBooleanWords.combine_polyTime _ _ _
      (polyTime_comp (g:=routeCheckW) routeCheckW_polyTime rtIn_polyTime)
      (polyTime_comp (g:=checkW) checkW_polyTime
        (polyTime_comp (g:=recWordsW) recWordsW_polyTime
          (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=traversalW) traversalW_polyTime rtIn_polyTime)))))

theorem maskCheckW_spec (m : MaskAdapter.Mesh) (fws : List Word) (mask : Word)
    (hf : PairOverlap.Rel2 RepFace fws m.faces) :
    maskCheckW (pairWords (encodeList fws) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))=
      [MaskAdapter.check m mask] := by
  have hl : fws.length=m.faces.length := LayoutTools.Rel2.length_eq hf
  have hrt : rtIn (pairWords (encodeList fws) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))=
      pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf)) mask) := by
    simp [rtIn, countW_spec, hl]
  unfold maskCheckW
  rw [RegisteredBooleanWords.combine_spec, RegisteredBooleanWords.combine_spec]
  simp only [firstWord_pair, secondWord_pair, hrt, checkMeshW_spec m fws hf, routeCheckW_spec m mask,
    List.headD_cons, MaskAdapter.check]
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
  rw [hrec, checkW_spec _ _ (records_rep m fws hf _ hsrc)]
  simp

end ConvexUnfolding.SectionI.ExteriorTest.ViewCheck
