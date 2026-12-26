module

public import ConvexUnfolding.Nets.Exterior.ViewExtract
public import ConvexUnfolding.Nets.Exterior.ExtAcceptance

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered program for test X2

`x2` (module `ExtAcceptance`) splits into a combinatorial part that depends only on `N` and
the exterior mask `e` (`asmData N e`: the two assemblies as increasing actual face lists `A`
and the retained hinges as actual face pairs `R`, or `none` when Python would reject or raise)
and the geometric part, `MaskAdapter.check` on each view mesh (`x2_eq_asm`).

`x2WOf asmW` is registered from the target word: front end (`parseOkW`,
`faceWordsW (listsOf bits)`, `edgeWordsOfBits`), a registered range test, and
`ViewExtract.viewW` on every assembly. The combinatorial part is the parameter `asmW`
(on `pairWords x e`) with the hypothesis `asmW (pairWords x e) = asmWordOf (asmData (srcN x) e)`.

* `x2WOf_polyTime : PolyTime asmW → PolyTime (x2WOf asmW)`;
* `x2WOf_meaning`: under the `asmW` hypothesis, for all `x bits e`,
  `(x2WOf asmW (pairWords x (pairWords bits e))).headD false =
   (match BinaryTarget.parseMesh bits with | some m => x2 m (srcN x) e | none => false)`,
  i.e. exactly the hypothesis `h2` of `extWOfP_meaning`.

Not done: a registered `asmW` (it needs `actIdx N`, the serializer order of the
`2N+1798` labelled faces, and Python `tree_parts` on the 1800 fixed faces as a word program).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE ConvexUnfolding.SectionG
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length edgeWordOf)
open ConvexUnfolding.SectionG.EdgeWordTools (lenLE lenLE_pair lenLE_polyTime)
open ConvexUnfolding.SectionG.MeshRecords
open ConvexUnfolding.SectionG.EdgeIntegration
open ConvexUnfolding.SectionG.RouteTraversal (countW countW_polyTime countW_spec)
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (portOuter iteT iteF)
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract
open ConvexUnfolding.SectionI.Interface (W srcN)

/-! ### The combinatorial part of X2 -/

/-- Python `fixed_face_forest` + `face_order_map`: the two assemblies (actual faces, increasing)
with the retained hinges as actual face pairs; `none` where Python rejects or raises. -/
def asmData (N : Nat) (e : List Bool) : Option (List (List Nat × List (Nat × Nat))) :=
  let ps := retainedPairs N e
  match ufTreeParts (nFaces N) (fixedL N) ps with
  | none => none
  | some parts =>
    if parts.length==2 &&
      partIdx parts 0==partIdx parts 1 && partIdx parts (2*N)==partIdx parts (portOuter N 0) &&
      partIdx parts 0!=partIdx parts (2*N) then
      some (parts.map (fun part => (viewFaces N part, ps.map (fun q => (actIdx N q.1, actIdx N q.2)))))
    else none

theorem viewMesh_eq (m : MaskAdapter.Mesh) (N : Nat) (ps : List (Nat × Nat)) (part : List Nat) :
    viewMesh m N ps part=viewMeshA m (viewFaces N part) (ps.map (fun q => (actIdx N q.1, actIdx N q.2))) := by
  unfold viewMesh viewMeshA
  have hr : isRetained N ps=isRetA (ps.map (fun q => (actIdx N q.1, actIdx N q.2))) := by
    funext E; simp [isRetained, isRetA, List.any_map, Function.comp_def]
  rw [hr]; rfl

/-- `x2` through `asmData`. -/
theorem x2_eq_asm (m : MaskAdapter.Mesh) (N : Nat) (e : W) :
    x2 m N e=(match asmData N e with
      | none => false
      | some l => l.all (fun d => MaskAdapter.check (viewMeshA m d.1 d.2).1 (viewMeshA m d.1 d.2).2)) := by
  unfold x2 asmData
  simp only
  cases ufTreeParts (nFaces N) (fixedL N) (retainedPairs N e) with
  | none => rfl
  | some parts =>
    simp only
    by_cases hc : (parts.length==2 && partIdx parts 0==partIdx parts 1 &&
        partIdx parts (2*N)==partIdx parts (portOuter N 0) && partIdx parts 0!=partIdx parts (2*N))=true
    · rw [iteT hc]
      simp only [Bool.and_eq_true] at hc
      simp only [hc, Bool.true_and, List.all_map, Function.comp_def, viewMesh_eq]
    · rw [iteF hc]
      simp only [Bool.not_eq_true] at hc
      simp only [Bool.and_eq_false_iff] at hc ⊢
      rcases hc with ((h|h)|h)|h <;> simp [h]

/-! ### Encoding of the combinatorial part -/

def encD (d : List Nat × List (Nat × Nat)) : Word :=
  pairWords (encodeList (d.1.map ctr)) (encodeList (d.2.map pairCtr))

def asmWordOf : Option (List (List Nat × List (Nat × Nat))) → Word
  | none => pairWords [false] []
  | some l => pairWords [true] (encodeList (l.map encD))

/-! ### A view mesh with a face out of range is rejected -/

theorem check_out_of_range (m : MaskAdapter.Mesh) (A : List Nat) (R : List (Nat × Nat)) (a : Nat)
    (ha : a∈A) (hge : m.faces.length≤a) :
    MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2=false := by
  have hi : A.idxOf a<A.length := List.idxOf_lt_length_of_mem ha
  have hmesh : MaskAdapter.checkMesh (viewMeshA m A R).1=false := by
    unfold MaskAdapter.checkMesh
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have h2 := h.1.2 (A.idxOf a) (by simp [viewMeshA, hi])
    have hf : MaskAdapter.faceAt (viewMeshA m A R).1 (A.idxOf a)=MaskAdapter.faceAt m a := by
      simp only [viewMeshA, MaskAdapter.faceAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, List.getElem_idxOf]
    have hd : MaskAdapter.faceAt m a=MaskAdapter.defaultFace := by
      simp [MaskAdapter.faceAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rw [hf, hd] at h2
    simp [MaskAdapter.defaultFace] at h2
  simp [MaskAdapter.check, hmesh]

/-! ### The program -/

/-- Range test `a < #faces` on `pairWords (ctr n) (ctr a)`. -/
def inRangeW (w : Word) : Word := lenLE (pairWords (pairWords [] (secondWord w)) (firstWord w))

theorem inRangeW_polyTime : PolyTime inRangeW :=
  polyTime_comp (g:=lenLE) lenLE_polyTime
    (pairWith_polyTime _ _ (pair_const_polyTime _ _ secondWord_polyTime) firstWord_polyTime)

/-- Test of one assembly: on `pairWords (pairWords F E) (encD d)`. -/
def asmTest (w : Word) : Word :=
  RegisteredBooleanWords.combine (fun a b => a && b)
    (fun w => allWith inRangeW (pairWords (countW (firstWord (firstWord w))) (firstWord (secondWord w))))
    (fun w => viewW (pairWords (firstWord (firstWord w)) (pairWords (secondWord (firstWord w)) (secondWord w)))) w

theorem asmTest_polyTime : PolyTime asmTest := by
  have f1 : PolyTime (fun w => firstWord (firstWord w)) := polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime
  have f2 : PolyTime (fun w => secondWord (firstWord w)) := polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime
  exact RegisteredBooleanWords.combine_polyTime _ _ _
    (polyTime_comp (g:=allWith inRangeW) (allWith_polyTime _ inRangeW_polyTime)
      (pairWith_polyTime _ _ (polyTime_comp (g:=countW) countW_polyTime f1)
        (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)))
    (polyTime_comp (g:=viewW) viewW_polyTime (pairWith_polyTime _ _ f1 (pairWith_polyTime _ _ f2 secondWord_polyTime)))

/-- **Registered X2**, on `pairWords x (pairWords bits e)`. -/
def x2WOf (asmW : W → W) : W → W :=
  RegisteredBooleanWords.combine (fun a b => a && b)
    (fun w => MeshCheck.parseOkW (firstWord (secondWord w)))
    (RegisteredBooleanWords.combine (fun a b => a && b)
      (fun w => firstWord (asmW (pairWords (firstWord w) (secondWord (secondWord w)))))
      (fun w => allWith asmTest (pairWords
        (pairWords (faceWordsW (HullPipeline.listsOf (firstWord (secondWord w))))
          (secondWord (edgeWordsOfBits (firstWord (secondWord w)))))
        (secondWord (asmW (pairWords (firstWord w) (secondWord (secondWord w))))))))

theorem x2WOf_polyTime (asmW : W → W) (ha : PolyTime asmW) : PolyTime (x2WOf asmW) := by
  have hb : PolyTime (fun w => firstWord (secondWord w)) := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  have hx : PolyTime (fun w => asmW (pairWords (firstWord w) (secondWord (secondWord w)))) :=
    polyTime_comp (g:=asmW) ha (pairWith_polyTime _ _ firstWord_polyTime
      (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime))
  exact RegisteredBooleanWords.combine_polyTime _ _ _
    (polyTime_comp (g:=MeshCheck.parseOkW) MeshCheck.parseOkW_polyTime hb)
    (RegisteredBooleanWords.combine_polyTime _ _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime hx)
      (polyTime_comp (g:=allWith asmTest) (allWith_polyTime _ asmTest_polyTime)
        (pairWith_polyTime _ _
          (pairWith_polyTime _ _
            (polyTime_comp (g:=faceWordsW) faceWordsW_polyTime
              (polyTime_comp (g:=HullPipeline.listsOf) HullPipeline.listsOf_polyTime hb))
            (polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=edgeWordsOfBits) edgeWordsOfBits_polyTime hb)))
          (polyTime_comp (g:=secondWord) secondWord_polyTime hx))))

/-! ### Meaning -/

/-- The face words of a parsed body. -/
theorem parsed_faces (bits : Word) (m : MaskAdapter.Mesh) (h : BinaryTarget.parseMesh bits=some m) :
    ∃ fws, faceWordsW (HullPipeline.listsOf bits)=encodeList fws ∧ PairOverlap.Rel2 RepFace fws m.faces := by
  obtain ⟨d, es, hd, hhull, _, hm, _⟩ := parseMesh_some bits m h
  obtain ⟨ws, rs, hstream, hpts, hF⟩ := HullStreams.streamWord_some bits d hd
  have hlists : HullPipeline.listsOf bits=pairWords (encodeList ws) (encodeList rs) := by
    simp [HullPipeline.listsOf, hstream]
  have hlab : ∀ fc, fc∈d.faces → fc.a<(BinaryTarget.points d).length ∧ fc.b<(BinaryTarget.points d).length ∧
      fc.c<(BinaryTarget.points d).length := by
    intro fc hfc
    have hmem : fc.label∈BinaryTarget.faceLabels d := List.mem_map.mpr ⟨fc, hfc, rfl⟩
    simpa [BinaryTarget.FaceCode.label] using hullFacets_bounds _ _ hhull _ hmem
  refine ⟨rs.map (fun r => fwOf (pairWords (encodeList ws) r)), ?_, ?_⟩
  · rw [hlists]; exact cmapW_spec _ _ _ _ (fun r _ => fwOf_length ws r)
  · rw [hm]; exact faces_rep ws _ hpts hF hlab

theorem asmTest_spec (m : MaskAdapter.Mesh) (fws : List Word) (hf : PairOverlap.Rel2 RepFace fws m.faces)
    (d : List Nat × List (Nat × Nat)) :
    (asmTest (pairWords (pairWords (encodeList fws) (encodeList (m.edges.map edgeWordOf))) (encD d))).headD false=
      MaskAdapter.check (viewMeshA m d.1 d.2).1 (viewMeshA m d.1 d.2).2 := by
  have hl : fws.length=m.faces.length := LayoutTools.Rel2.length_eq hf
  have hrange : (allWith inRangeW (pairWords (ctr fws.length) (encodeList (d.1.map ctr)))).headD false=
      d.1.all (fun a => decide (a<m.faces.length)) := by
    rw [allWith_spec, List.all_map]
    simp only [List.headD_cons, Function.comp_def, inRangeW, firstWord_pair, secondWord_pair, lenLE_pair,
      Complexity.pairWords_length, List.length_nil, ctr_length, hl]
    apply List.all_congr rfl; intro a; simp; omega
  simp only [asmTest, RegisteredBooleanWords.combine_spec, firstWord_pair, secondWord_pair, countW_spec, encD,
    List.headD_cons]
  rw [hrange]
  by_cases hA : ∀ a, a∈d.1 → a<m.faces.length
  · have hall : d.1.all (fun a => decide (a<m.faces.length))=true := List.all_eq_true.mpr (fun a ha => by simp [hA a ha])
    rw [hall, Bool.true_and]
    have := viewW_spec m fws d.1 d.2 hf hA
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
    exact hne (check_out_of_range m d.1 d.2 a ha (by omega))

theorem x2WOf_meaning (asmW : W → W)
    (hasm : ∀ x e, asmW (pairWords x e)=asmWordOf (asmData (srcN x) e)) (x bits e : W) :
    (x2WOf asmW (pairWords x (pairWords bits e))).headD false=
      (match BinaryTarget.parseMesh bits with | some m => x2 m (srcN x) e | none => false) := by
  simp only [x2WOf, RegisteredBooleanWords.combine_spec, firstWord_pair, secondWord_pair, List.headD_cons, hasm]
  have hp := MeshCheck.hparse_discharged bits
  cases hm : BinaryTarget.parseMesh bits with
  | none => rw [hm] at hp; simp only [Option.isSome_none] at hp; rw [hp]; rfl
  | some m =>
    rw [hm] at hp
    simp only [Option.isSome_some] at hp
    rw [hp, Bool.true_and]
    show _=x2 m (srcN x) e
    rw [x2_eq_asm]
    obtain ⟨fws, hF, hrel⟩ := parsed_faces bits m hm
    rw [hF, edges_of_parseMesh bits m hm, secondWord_pair]
    cases asmData (srcN x) e with
    | none => simp [asmWordOf]
    | some l =>
      simp only [asmWordOf, firstWord_pair, secondWord_pair, List.headD_cons, Bool.true_and, allWith_spec,
        List.all_map, Function.comp_def]
      apply List.all_congr rfl
      intro d
      exact asmTest_spec m fws hrel d

/-! ### Composition with `extWOfP` -/

theorem extWOf_asm_polyTime (x1W asmW bodyW : W → W) (h1 : PolyTime x1W) (ha : PolyTime asmW)
    (hb : PolyTime bodyW) : PolyTime (extWOfP x1W (x2WOf asmW) bodyW) :=
  extWOfP_polyTime x1W (x2WOf asmW) bodyW h1 (x2WOf_polyTime asmW ha) hb

/-- Interface `extWOf_meaning` with the registered X2: remaining parameters are X1 (`x1`, `x1W`)
and the combinatorial assembly program `asmW`. -/
theorem extWOf_asm_meaning (x1 : W → W → Bool) (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=asmWordOf (asmData (srcN x) e)) :
    ∀ x src e, BinarySource.parse x=some src →
      ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWOfP x1W (x2WOf asmW) bodyW) x e=
        (ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e && accP x1 bodyW x e) :=
  extWOfP_meaning x1 x1W (x2WOf asmW) bodyW h1 (x2WOf_meaning asmW hasm)

end ConvexUnfolding.SectionI.Ext
