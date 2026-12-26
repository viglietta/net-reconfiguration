module

public import ConvexUnfolding.Nets.Canonical.BodyLayout
public import ConvexUnfolding.Nets.Body.Spec
public import ConvexUnfolding.Input.HullFacetUniqueness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `hCheck` for the frozen constructor body `Con.bodyData H`

Proved here:

* `facesRealise_of_perm`: a duplicate-free facet list that is a permutation of the sorted
  triples `(fullFaces N).map Con.sortLabel` satisfies `FacesRealise`;
* `spliceLabels_perm`: the face list `SourceReferenceSplice.fullLabels N` (CON's
  `facetLabels o`) is a permutation of the face list `ExteriorMesh.fullFaces N`;
* `faceLabels_bodyData_perm`: on a valid word, the facet labels of `Con.bodyData H x` are a
  permutation of `(fullFaces (srcN x)).map Con.sortLabel` (from `Con.physicalBody_spec`);
* **`check_spec_con`**: for every `H`, `TheoremVSpec (Con.bodyData H)` implies
  `Interface.CheckSpec (fun x => meshOf (Con.bodyData H x)) (geoCon H)`, where
  `geoCon H := geoData (Con.bodyData H)`. No other hypothesis.

With `H := Ext.coeffHeight` and VAL's
`theoremV Ext.coeffHeight Ext.coeffHeight_pos`, this is the interface's `CanB.check_spec`
for `CanB.geo := geoCon Ext.coeffHeight`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

/-- `geo` for the frozen constructor at coefficient height `H`. The interface's `CanB.geo` is
`geoCon Ext.coeffHeight`. -/
def geoCon (H : W → Nat) : W → W → Bool := geoData (Con.bodyData H)

/-! ### 1. From a permutation to a face renumbering -/

theorem containsVertex_sortLabel (t : Tri) (v : Nat) :
    BinaryTarget.containsVertex (Con.sortLabel t) v=true ↔ Corner v t := by
  rcases t with ⟨a,b,c⟩
  unfold Con.sortLabel Corner BinaryTarget.containsVertex
  simp only [decide_eq_true_eq, Nat.min_def, Nat.max_def]
  repeat' split
  all_goals omega

theorem getD_mem_of_lt {α : Type} (l : List α) (i : Nat) (d : α) (h : i<l.length) : l.getD i d∈l := by
  rw [getD_lt _ h]; exact List.getElem_mem _

theorem getD_idxOf {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a d : α) (h : a∈l) :
    l.getD (l.idxOf a) d=a := by
  rw [getD_lt _ (List.idxOf_lt_length_of_mem h)]; exact List.getElem_idxOf _

theorem idxOf_getD {α : Type} [BEq α] [LawfulBEq α] (l : List α) (hn : l.Nodup) (i : Nat) (d : α)
    (h : i<l.length) : l.idxOf (l.getD i d)=i := by
  rw [getD_lt _ h]; exact List.Nodup.idxOf_getElem hn i h

/-- **A duplicate-free permutation of the sorted faces is a face renumbering.** -/
theorem facesRealise_of_perm (fs : List BinaryTarget.FacetLabel) (N : Nat) (hn : fs.Nodup)
    (hp : fs.Perm ((fullFaces N).map Con.sortLabel)) : FacesRealise fs N := by
  have hl : fs.length=2*N+1798 := by rw [hp.length_eq, List.length_map, fullFaces_length]
  have hl2 : ((fullFaces N).map Con.sortLabel).length=2*N+1798 := by
    rw [List.length_map, fullFaces_length]
  have hn2 := hp.nodup_iff.mp hn
  let d0 : BinaryTarget.FacetLabel := ⟨0,0,0⟩
  refine ⟨hl, fun f => ((fullFaces N).map Con.sortLabel).idxOf (fs.getD f d0),
    fun g => fs.idxOf (((fullFaces N).map Con.sortLabel).getD g d0), ?_, ?_, ?_⟩
  · intro f hf
    simp only
    have hm : fs.getD f d0∈(fullFaces N).map Con.sortLabel :=
      hp.mem_iff.mp (getD_mem_of_lt _ _ _ (by omega))
    refine ⟨by have := List.idxOf_lt_length_of_mem hm; omega, ?_⟩
    rw [getD_idxOf _ _ _ hm, idxOf_getD _ hn _ _ (by omega)]
  · intro g hg
    simp only
    have hm : ((fullFaces N).map Con.sortLabel).getD g d0∈fs :=
      hp.mem_iff.mpr (getD_mem_of_lt _ _ _ (by omega))
    refine ⟨by have := List.idxOf_lt_length_of_mem hm; omega, ?_⟩
    rw [getD_idxOf _ _ _ hm, idxOf_getD _ hn2 _ _ (by omega)]
  · intro f v hf
    have hm : fs.getD f d0∈(fullFaces N).map Con.sortLabel :=
      hp.mem_iff.mp (getD_mem_of_lt _ _ _ (by omega))
    have hi := List.idxOf_lt_length_of_mem hm
    have e : fs.getD f ⟨0,0,0⟩=Con.sortLabel (FF N (((fullFaces N).map Con.sortLabel).idxOf (fs.getD f d0))) := by
      have h1 := getD_idxOf _ _ d0 hm
      rw [getD_lt _ hi, List.getElem_map] at h1
      rw [List.length_map] at hi
      unfold FF
      rw [getD_lt _ hi]
      exact h1.symm
    rw [e, containsVertex_sortLabel]

/-! ### 2. The constructor's faces are those of the mesh -/

theorem spliceLabels_perm (N : Nat) :
    (SectionD.SourceReferenceSplice.fullLabels N).Perm (fullFaces N) := by
  unfold SectionD.SourceReferenceSplice.fullLabels SectionD.SourceReferenceSplice.splice fullFaces
  have hfix : (SectionD.SourceReferenceSplice.fixedLabels N).drop 1=extFaces N := by
    unfold SectionD.SourceReferenceSplice.fixedLabels extFaces extFaces0
    rw [List.map_drop]
  have hpart := SectionD.SourceReferenceSplice.retained_partition (SectionD.SourceReferenceSplice.fixedLabels N)
  rw [hfix] at hpart
  rw [hfix, srcFaces]
  conv => rhs; rw [← hpart]
  generalize SectionD.SourceRows.labels 2 285 N=S
  generalize (extFaces N).take 561=B
  generalize (SectionD.SourceReferenceSplice.fixedLabels N).drop 562=D
  have hS := List.take_append_drop 1 S
  rw [show S.take 1++B++S.drop 1++D=S.take 1++(B++S.drop 1)++D by simp only [List.append_assoc]]
  refine ((List.perm_append_comm.append_left _).append_right _).trans ?_
  rw [show S.take 1++(S.drop 1++B)++D=(S.take 1++S.drop 1)++(B++D) by simp only [List.append_assoc], hS]

theorem faceLabels_data (b : PhysicalBody) : BinaryTarget.faceLabels b.data=b.faces.map Prod.fst := by
  unfold BinaryTarget.faceLabels PhysicalBody.data
  rw [List.map_map]
  rfl

/-- **The body's facet labels are the sorted faces of the mesh, up to order.** -/
theorem faceLabels_bodyData_perm (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) :
    (BinaryTarget.faceLabels (Con.bodyData H x)).Perm ((fullFaces (srcN x)).map Con.sortLabel) := by
  obtain ⟨o,hr,_⟩ := Con.reference_spec H x src hx
  obtain ⟨_,_,_,_,_,hperm,_,hlen,hfl,_⟩ := Con.physicalBody_spec H x src hx o hr
  unfold Con.bodyData
  rw [faceLabels_data]
  have h1 := hperm.map Prod.fst
  rw [List.map_map] at h1
  have hzl : ((Con.facetLabels o).zip o.facets).length=1798+2*srcN x := by
    rw [← hlen, hperm.length_eq, List.length_map]
  have hll : (Con.facetLabels o).length=1798+2*srcN x := by
    rw [hfl, SectionD.SourceReferenceSplice.fullLabels_length]
  have hfst : (Prod.fst ∘ Con.facetRecord (Con.squeezeOf (Con.schedule H x).k))=
      (Con.sortLabel ∘ Prod.fst) := rfl
  rw [hfst, ← List.map_map, List.map_fst_zip (by rw [List.length_zip] at hzl; omega), hfl] at h1
  exact h1.trans ((spliceLabels_perm (srcN x)).map _)

/-! ### 3. `hCheck` for the constructor body -/

/-- **`hCheck` for the frozen constructor body at any coefficient height `H`**, from Theorem V. -/
theorem check_spec_con (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) :
    CheckSpec (fun x => meshOf (Con.bodyData H x)) (geoCon H) := by
  refine check_spec_faces (Con.bodyData H) hV ?_
  intro x src hx
  have hs := (hV x src hx).2.1
  cases hmd : BinaryTarget.meshFromData (Con.bodyData H x) with
  | none => rw [hmd] at hs; simp at hs
  | some msh =>
    obtain ⟨hhull,_,_,_⟩ := HullEdgeIncidence.meshFromData_decomposition _ msh hmd
    exact facesRealise_of_perm _ _ (HullFacetUniqueness.hullFacets_nodup _ _ hhull)
      (faceLabels_bodyData_perm H x src hx)

end ConvexUnfolding.SectionI.CanB
