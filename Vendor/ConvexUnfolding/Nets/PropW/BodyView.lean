module

public import ConvexUnfolding.Nets.PropW.ViewValid
public import ConvexUnfolding.Nets.PropW.LocalComb
public import ConvexUnfolding.Nets.Exterior.BodyFaces

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `WValid` for the canonical assemblies of the constructor body; Proposition W reduced to `WGeom`

Module `ConvexUnfolding.Nets.PropW.BodyView`, namespace `ConvexUnfolding.SectionI.PropW.BodyView`.

Proved here:

* `edge_incident`, `edge_of_label`, **`facePair_nodup`** (any `meshFromData d = some m`): the edge at
  sorted position `k` is incident exactly to the facets containing its label; every label has its
  edge; distinct edges join distinct unordered facet pairs (two distinct strictly increasing facets
  of a hull share at most one edge);
* `body_faces` (constructor body, valid word, `meshFromData` succeeding): the mesh has
  `nFaces N` faces; `actIdx N` is a bijection of `[0, nFaces N)` and the facet at `actIdx N f` is the
  sorted label triple of face `f` of `fullFaces N` (CANB's identification, EXT's `bodyFaces`);
* `body_edge_of_label`: a label carried by exactly the two faces `q.1, q.2` of `fullFaces N` gives a
  body edge joining `actIdx N q.1` and `actIdx N q.2`;
* `retained_label`: every retained pair of X2 is such a pair (exterior labels by CANB's
  `incid_ext_two`, the hinge `(2, 285)` by CANB's `incid_src`);
* **`wvalid_body`**: `WValid (meshOf (Con.bodyData H x)) (srcN x) e0 part` for both canonical parts,
  for every `H` and every valid `x`, assuming only `TheoremVSpec (Con.bodyData H)` (of which only
  `meshFromData … isSome` is used; VAL);
* **`comb_valid`**: the combinatorial half of CANB's `hX2` for every valid input:
  `∃ parts, WComb (srcN x) e0 parts ∧ ∀ part ∈ parts, WValid …`;
* **`x2_of_wgeom`**: CANB's `hX2` (`Ext.x2 (meshOf (Con.bodyData H x)) (srcN x) e0 = true` on every
  valid word) from `TheoremVSpec (Con.bodyData H)` and `WGeom` of the two explicit canonical parts.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.BodyView

open ConvexUnfolding.MaskAdapter (Mesh Edge MeshValid EdgeValid)
open ConvexUnfolding.BinaryTarget (FacetLabel containsVertex edgeLabels faceLabels meshFromData incident)
open ConvexUnfolding.SectionI.PropW.TreeCert
open ConvexUnfolding.SectionI.PropW.ViewValid
open ConvexUnfolding.SectionI.PropW.LocalComb
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionG.SourcePatchLabels (Corner)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.CanB (e0 FF)
open ConvexUnfolding.SectionI.Interface (W srcN meshOf TheoremVSpec)

/-! ### Edges of a mesh built by `meshFromData` -/

section MeshLabels
variable (d : BinaryTarget.Data) (m : Mesh) (hm : meshFromData d=some m)
include hm

theorem edges_length : m.edges.length=(edgeLabels (faceLabels d)).length := by
  obtain ⟨_, _, hedges, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition d m hm
  exact BinaryTarget.mapPartial_length _ _ _ hedges

theorem edge_incident (k : Nat) (hk : k<m.edges.length) :
    incident (faceLabels d) ((edgeLabels (faceLabels d)).getD k (0,0))=[m.edges[k].face0, m.edges[k].face1] := by
  obtain ⟨_, _, hedges, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition d m hm
  have h := ConvexUnfolding.HullEdgeIncidence.mapPartial_index _ _ _ (0,0) ConvexUnfolding.MaskAdapter.defaultEdge
    hedges k (by rw [← edges_length d m hm]; exact hk)
  rw [getD_eq_getElem' _ _ _ hk] at h
  exact (ConvexUnfolding.HullEdgeIncidence.makeEdge_exact _ _ _ h).1

theorem facets_strict (f : FacetLabel) (hf : f∈faceLabels d) : f.a<f.b ∧ f.b<f.c := by
  obtain ⟨hhull, _, _, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition d m hm
  have := (BinaryTarget.mem_candidates _ f).mp ((BinaryTarget.hullFacets_membership _ _ hhull f).mp hf).1
  exact ⟨this.1, this.2.1⟩

theorem facets_nodup : (faceLabels d).Nodup := by
  obtain ⟨hhull, _, _, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition d m hm
  exact ConvexUnfolding.HullFacetUniqueness.hullFacets_nodup _ _ hhull

theorem label_lt (ℓ : Nat × Nat) (hℓ : ℓ∈edgeLabels (faceLabels d)) : ℓ.1<ℓ.2 := by
  obtain ⟨hhull, _, _, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition d m hm
  exact (ConvexUnfolding.HullEdgeIncidence.edgeLabels_bounds _ _ hhull ℓ hℓ).1

/-- Every label has its edge. -/
theorem edge_of_label (ℓ : Nat × Nat) (hℓ : ℓ∈edgeLabels (faceLabels d)) :
    ∃ k, ∃ _ : k<m.edges.length, (edgeLabels (faceLabels d)).getD k (0,0)=ℓ := by
  refine ⟨(edgeLabels (faceLabels d)).idxOf ℓ, ?_, ?_⟩
  · rw [edges_length d m hm]; exact List.idxOf_lt_length_of_mem hℓ
  · rw [getD_eq_getElem' _ _ _ (List.idxOf_lt_length_of_mem hℓ)]; exact List.getElem_idxOf _

end MeshLabels

theorem facet_eq_of_two_edges (a b c a' b' c' : Nat) (ℓ ℓ' : Nat × Nat) (hne : ℓ≠ℓ')
    (h1 : ℓ=(a,b) ∨ ℓ=(a,c) ∨ ℓ=(b,c)) (h2 : ℓ'=(a,b) ∨ ℓ'=(a,c) ∨ ℓ'=(b,c))
    (h3 : ℓ=(a',b') ∨ ℓ=(a',c') ∨ ℓ=(b',c')) (h4 : ℓ'=(a',b') ∨ ℓ'=(a',c') ∨ ℓ'=(b',c'))
    (hab : a<b) (hbc : b<c) (hab' : a'<b') (hbc' : b'<c') : a=a' ∧ b=b' ∧ c=c' := by
  obtain ⟨x, y⟩ := ℓ
  obtain ⟨z, w⟩ := ℓ'
  simp only [ne_eq, Prod.mk.injEq] at hne h1 h2 h3 h4
  omega

/-- **Distinct edges join distinct unordered facet pairs.** -/
theorem facePair_nodup (d : BinaryTarget.Data) (m : Mesh) (hm : meshFromData d=some m) :
    (m.edges.map facePair).Nodup := by
  have hv := BinaryTarget.meshFromData_valid d m hm
  have hEL := ConvexUnfolding.HullEdgeIncidence.edgeLabels_nodup (faceLabels d)
  have hlen := edges_length d m hm
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hli : i<(edgeLabels (faceLabels d)).length := by omega
  have hlj : j<(edgeLabels (faceLabels d)).length := by omega
  have hne : (edgeLabels (faceLabels d))[i]≠(edgeLabels (faceLabels d))[j] :=
    (List.pairwise_iff_getElem.mp hEL) i j hli hlj hij
  have inc_i := edge_incident d m hm i hi
  have inc_j := edge_incident d m hm j hj
  rw [getD_eq_getElem' _ _ _ hli] at inc_i
  rw [getD_eq_getElem' _ _ _ hlj] at inc_j
  have hEv := edgeValid_mem m hv _ (List.getElem_mem hi)
  have huv : m.edges[i].face0≠m.edges[i].face1 := hEv.2.2.1
  simp only [facePair] at heq
  have hc := (unord_eq_iff _ _).mp heq
  simp only at hc
  generalize m.edges[i].face0=u at inc_i hc huv
  generalize m.edges[i].face1=v at inc_i hc huv
  have hsame : (u∈incident (faceLabels d) (edgeLabels (faceLabels d))[j]) ∧
      (v∈incident (faceLabels d) (edgeLabels (faceLabels d))[j]) := by
    rw [inc_j]
    refine ⟨?_, ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
      rcases hc with ⟨h1, h2⟩|⟨h1, h2⟩ <;> omega
  have hui : u∈incident (faceLabels d) (edgeLabels (faceLabels d))[i] := by rw [inc_i]; simp
  have hvi : v∈incident (faceLabels d) (edgeLabels (faceLabels d))[i] := by rw [inc_i]; simp
  obtain ⟨hsu, hsv⟩ := hsame
  rw [ConvexUnfolding.HullEdgeIncidence.mem_incident_iff] at hui hvi hsu hsv
  obtain ⟨hul, hu1, hu2⟩ := hui
  obtain ⟨hvl, hv1, hv2⟩ := hvi
  obtain ⟨_, hu3, hu4⟩ := hsu
  obtain ⟨_, hv3, hv4⟩ := hsv
  rw [getD_eq_getElem' _ _ _ hul] at hu1 hu2 hu3 hu4
  rw [getD_eq_getElem' _ _ _ hvl] at hv1 hv2 hv3 hv4
  have sU := facets_strict d m hm _ (List.getElem_mem hul)
  have sV := facets_strict d m hm _ (List.getElem_mem hvl)
  have li := label_lt d m hm _ (List.getElem_mem hli)
  have lj := label_lt d m hm _ (List.getElem_mem hlj)
  have pU1 := (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ sU.1 sU.2 _).mpr ⟨li, hu1, hu2⟩
  have pU2 := (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ sU.1 sU.2 _).mpr ⟨lj, hu3, hu4⟩
  have pV1 := (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ sV.1 sV.2 _).mpr ⟨li, hv1, hv2⟩
  have pV2 := (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ sV.1 sV.2 _).mpr ⟨lj, hv3, hv4⟩
  have heqf : (faceLabels d)[u]=(faceLabels d)[v] := by
    have := facet_eq_of_two_edges _ _ _ _ _ _ _ _ hne pU1 pU2 pV1 pV2 sU.1 sU.2 sV.1 sV.2
    generalize (faceLabels d)[u]=F at this
    generalize (faceLabels d)[v]=F' at this
    obtain ⟨a, b, c⟩ := F
    obtain ⟨a', b', c'⟩ := F'
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl
  have hnd := facets_nodup d m hm
  apply huv
  rw [← List.Nodup.idxOf_getElem hnd u hul, ← List.Nodup.idxOf_getElem hnd v hvl, heqf]

/-! ### The constructor body -/

theorem sortTri_mem (N f : Nat) (hf : f<nFaces N) : sortTri (FF N f)∈sortedFaces N := by
  unfold sortedFaces
  rw [(List.mergeSort_perm _ _).mem_iff]
  apply List.mem_map.mpr
  refine ⟨FF N f, ?_, rfl⟩
  show (fullFaces N).getD f (0,0,0)∈fullFaces N
  exact getD_mem_lt _ _ _ (by rw [ConvexUnfolding.SectionI.CanB.fullFaces_length]; exact hf)

theorem sortedFaces_length (N : Nat) : (sortedFaces N).length=nFaces N := by
  unfold sortedFaces
  rw [(List.mergeSort_perm _ _).length_eq, List.length_map, ConvexUnfolding.SectionI.CanB.fullFaces_length]
  rfl

theorem actIdx_lt (N f : Nat) (hf : f<nFaces N) : actIdx N f<nFaces N := by
  show (sortedFaces N).idxOf (sortTri (FF N f))<_
  rw [← sortedFaces_length N]
  exact List.idxOf_lt_length_of_mem (sortTri_mem N f hf)

theorem sortedFaces_getElem_actIdx (N f : Nat) (hf : f<nFaces N) :
    (sortedFaces N)[actIdx N f]'(by rw [sortedFaces_length]; exact actIdx_lt N f hf)=sortTri (FF N f) :=
  List.getElem_idxOf _

/-- Facts on the constructor body's mesh (valid word, `meshFromData` succeeding). -/
theorem body_faces (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (m : Mesh) (hmd : meshFromData (Con.bodyData H x)=some m) :
    m.faces.length=nFaces (srcN x) ∧
    (∀ f f', f<nFaces (srcN x) → f'<nFaces (srcN x) → actIdx (srcN x) f=actIdx (srcN x) f' → f=f') ∧
    (∀ g, g<nFaces (srcN x) → ∃ f, f<nFaces (srcN x) ∧ actIdx (srcN x) f=g) ∧
    (∀ f, f<nFaces (srcN x) →
      (faceLabels (Con.bodyData H x)).getD (actIdx (srcN x) f) ⟨0,0,0⟩=toFL (sortTri (FF (srcN x) f))) := by
  generalize hN : srcN x=N
  have hfl := bodyFaces H x src hx
  rw [hN] at hfl
  obtain ⟨_, hfaces, _, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition _ m hmd
  have hnd := facets_nodup _ m hmd
  rw [hfl] at hnd
  have hsnd : (sortedFaces N).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
    exact hnd.imp (fun h e => h (by rw [e]))
  have hfnd : ((fullFaces N).map sortTri).Nodup := (List.mergeSort_perm _ _).nodup_iff.mp hsnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfaces, List.length_map]
    have : (faceLabels (Con.bodyData H x)).length=(Con.bodyData H x).faces.length := List.length_map _
    rw [← this, hfl, List.length_map, sortedFaces_length]
  · intro f f' hf hf' he
    have e1 := sortedFaces_getElem_actIdx N f hf
    have e2 := sortedFaces_getElem_actIdx N f' hf'
    simp only [he] at e1
    have heq : sortTri (FF N f)=sortTri (FF N f') := e1.symm.trans e2
    have hl : f<((fullFaces N).map sortTri).length := by
      rw [List.length_map, ConvexUnfolding.SectionI.CanB.fullFaces_length]; exact hf
    have hl' : f'<((fullFaces N).map sortTri).length := by
      rw [List.length_map, ConvexUnfolding.SectionI.CanB.fullFaces_length]; exact hf'
    have g1 : ((fullFaces N).map sortTri)[f]=sortTri (FF N f) := by
      rw [List.getElem_map]; show sortTri _=sortTri ((fullFaces N).getD f (0,0,0))
      rw [getD_eq_getElem']
    have g2 : ((fullFaces N).map sortTri)[f']=sortTri (FF N f') := by
      rw [List.getElem_map]; show sortTri _=sortTri ((fullFaces N).getD f' (0,0,0))
      rw [getD_eq_getElem']
    rw [← List.Nodup.idxOf_getElem hfnd f hl, ← List.Nodup.idxOf_getElem hfnd f' hl', g1, g2, heq]
  · intro g hg
    have hgl : g<(sortedFaces N).length := by rw [sortedFaces_length]; exact hg
    have hmem := (List.mergeSort_perm ((fullFaces N).map sortTri) lexLe3).mem_iff.mp (List.getElem_mem hgl)
    obtain ⟨t, ht, hte⟩ := List.mem_map.mp hmem
    obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem ht
    have hf' : f<nFaces N := by rw [ConvexUnfolding.SectionI.CanB.fullFaces_length] at hf; exact hf
    refine ⟨f, hf', ?_⟩
    show (sortedFaces N).idxOf (sortTri ((fullFaces N).getD f (0,0,0)))=g
    rw [getD_eq_getElem' _ _ _ hf, hte]
    exact List.Nodup.idxOf_getElem hsnd g hgl
  · intro f hf
    rw [hfl, getD_eq_getElem' _ _ _ (by rw [List.length_map, sortedFaces_length]; exact actIdx_lt N f hf),
      List.getElem_map, sortedFaces_getElem_actIdx N f hf]

theorem contains_toFL (t : Tri) (v : Nat) : containsVertex (toFL (sortTri t)) v=true ↔ Corner v t :=
  ConvexUnfolding.SectionI.CanB.containsVertex_sortLabel t v

/-- **A label carried by exactly two faces gives the body edge between their images.** -/
theorem body_edge_of_label (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (m : Mesh) (hmd : meshFromData (Con.bodyData H x)=some m) (q ℓ : Nat × Nat) (hℓ : ℓ.1<ℓ.2)
    (hq1 : q.1<nFaces (srcN x)) (hq2 : q.2<nFaces (srcN x))
    (hiff : ∀ g, g<nFaces (srcN x) → (hasEdge (FF (srcN x) g) ℓ=true ↔ g=q.1 ∨ g=q.2)) :
    ∃ E, E∈m.edges ∧ facePair E=unord (actIdx (srcN x) q.1, actIdx (srcN x) q.2) := by
  obtain ⟨hlen, hinj, hsurj, hget⟩ := body_faces H x src hx m hmd
  generalize hN : srcN x=N at hlen hinj hsurj hget hq1 hq2 hiff ⊢
  generalize hd : Con.bodyData H x=d at hmd hget
  have hv := BinaryTarget.meshFromData_valid d m hmd
  have hfl : (faceLabels d).length=nFaces N := by
    obtain ⟨_, hfaces, _, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition _ m hmd
    rw [← hlen, hfaces, List.length_map]; exact List.length_map _
  -- containment of the label in the facet of face `f`
  have hcont : ∀ f, f<nFaces N → ((containsVertex ((faceLabels d).getD (actIdx N f) ⟨0,0,0⟩) ℓ.1=true ∧
      containsVertex ((faceLabels d).getD (actIdx N f) ⟨0,0,0⟩) ℓ.2=true) ↔ (f=q.1 ∨ f=q.2)) := by
    intro f hf
    rw [hget f hf, contains_toFL, contains_toFL, ← ConvexUnfolding.SectionI.CanB.hasEdge_iff_corners _ _ hℓ]
    exact hiff f hf
  -- the label is an edge label of the mesh
  have hmemℓ : ℓ∈edgeLabels (faceLabels d) := by
    rw [ConvexUnfolding.TriangleEdges.mem_edgeLabels_iff]
    have hlt : actIdx N q.1<(faceLabels d).length := by rw [hfl]; exact actIdx_lt N _ hq1
    have hc := (hcont q.1 hq1).mpr (Or.inl rfl)
    rw [getD_eq_getElem' _ _ _ hlt] at hc
    have hs := facets_strict d m hmd _ (List.getElem_mem hlt)
    exact ⟨_, List.getElem_mem hlt, (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ hs.1 hs.2 ℓ).mpr ⟨hℓ, hc.1, hc.2⟩⟩
  obtain ⟨k, hk, hkℓ⟩ := edge_of_label d m hmd ℓ hmemℓ
  have hinc := edge_incident d m hmd k hk
  rw [hkℓ] at hinc
  have hmemI : ∀ g, g∈incident (faceLabels d) ℓ ↔ g=m.edges[k].face0 ∨ g=m.edges[k].face1 := by
    intro g; rw [hinc]; simp
  have himg : ∀ f, f<nFaces N → (actIdx N f∈incident (faceLabels d) ℓ ↔ (f=q.1 ∨ f=q.2)) := by
    intro f hf
    rw [ConvexUnfolding.HullEdgeIncidence.mem_incident_iff, ← hcont f hf, hfl]
    exact ⟨fun h => h.2, fun h => ⟨actIdx_lt N f hf, h⟩⟩
  have hEv := edgeValid_mem m hv _ (List.getElem_mem hk)
  have hf0 : m.edges[k].face0<nFaces N := by rw [← hlen]; exact hEv.1
  have hf1 : m.edges[k].face1<nFaces N := by rw [← hlen]; exact hEv.2.1
  obtain ⟨f0, hf0n, he0⟩ := hsurj _ hf0
  obtain ⟨f1, hf1n, he1⟩ := hsurj _ hf1
  have a1 := (hmemI (actIdx N q.1)).mp ((himg q.1 hq1).mpr (Or.inl rfl))
  have a2 := (hmemI (actIdx N q.2)).mp ((himg q.2 hq2).mpr (Or.inr rfl))
  have b0 := (himg f0 hf0n).mp ((hmemI _).mpr (Or.inl he0))
  have b1 := (himg f1 hf1n).mp ((hmemI _).mpr (Or.inr he1))
  have c0 : m.edges[k].face0=actIdx N q.1 ∨ m.edges[k].face0=actIdx N q.2 := by
    rw [← he0]; rcases b0 with h|h <;> rw [h] <;> simp
  have c1 : m.edges[k].face1=actIdx N q.1 ∨ m.edges[k].face1=actIdx N q.2 := by
    rw [← he1]; rcases b1 with h|h <;> rw [h] <;> simp
  have hne : m.edges[k].face0≠m.edges[k].face1 := hEv.2.2.1
  refine ⟨m.edges[k], List.getElem_mem hk, ?_⟩
  apply (unord_eq_iff _ _).mpr
  simp only
  generalize m.edges[k].face0=u at a1 a2 c0 c1 hne
  generalize m.edges[k].face1=v at a1 a2 c0 c1 hne
  generalize actIdx N q.1=a at a1 a2 c0 c1
  generalize actIdx N q.2=b at a1 a2 c0 c1
  omega

/-- Every retained pair of X2 is carried by one label of exactly its two faces. -/
theorem retained_label (N : Nat) (hN : 1≤N) (e : W) (q : Nat × Nat) (hq : q∈retainedPairs N e) :
    q.1<nFaces N ∧ q.2<nFaces N ∧ ∃ ℓ : Nat × Nat, ℓ.1<ℓ.2 ∧
      ∀ g, g<nFaces N → (hasEdge (FF N g) ℓ=true ↔ g=q.1 ∨ g=q.2) := by
  unfold retainedPairs at hq
  obtain ⟨hq, hfix⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hfix
  have hb : ∀ a, a∈fixedL N → a<nFaces N := fun a ha => List.mem_range.mp (List.mem_filter.mp ha).1
  refine ⟨hb _ hfix.1, hb _ hfix.2, ?_⟩
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    have hy' := List.mem_range.mp (List.mem_filter.mp hy).1
    refine ⟨(extEdges N).getD y (0,0), ConvexUnfolding.SectionI.CanB.extEdges_lt N _
      (getD_mem_lt _ _ _ (by rw [extEdges_length]; exact hy')), fun g hg => ?_⟩
    have hi := ConvexUnfolding.SectionI.CanB.incid_ext_two N y hN hy'
    have := ConvexUnfolding.SectionI.CanB.mem_incid_full N ((extEdges N).getD y (0,0)) g
    rw [hi] at this
    constructor
    · intro he
      have := this.mpr ⟨hg, he⟩
      simpa using this
    · intro he
      exact (this.mp (by rcases he with rfl|rfl <;> simp)).2
  · rw [List.mem_singleton.mp h, hinge20_eq N hN]
    refine ⟨(2,285), by decide, fun g hg => ?_⟩
    have hs := ConvexUnfolding.SectionI.CanB.incid_src N 0 0 (by omega) (by decide) g hg
    rw [show srcEdge (3*0+0)=(2,285) by decide,
      ConvexUnfolding.SectionG.SourcePatchDual.patchEnds_explicit N 0 0 (by omega)] at hs
    simpa using hs

/-! ### `WValid` and the reduction of `hX2` to `WGeom` -/

theorem fixedL_nodup (N : Nat) : (fixedL N).Nodup := List.nodup_range.filter _

/-- **Goal (2): `WValid` for both canonical parts**, for every `H` and valid `x`, from Theorem V. -/
theorem wvalid_body (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (part : List Nat) (hp : part∈partsN (srcN x)) :
    WValid (meshOf (Con.bodyData H x)) (srcN x) e0 part := by
  have hs := (hV x src hx).2.1
  have hN := srcN_pos x src hx
  cases hmd : meshFromData (Con.bodyData H x) with
  | none => rw [hmd] at hs; simp at hs
  | some m =>
    have hme : meshOf (Con.bodyData H x)=m := by simp [meshOf, hmd]
    rw [hme]
    obtain ⟨hlen, hinj, _, _⟩ := body_faces H x src hx m hmd
    have hv := BinaryTarget.meshFromData_valid _ m hmd
    obtain ⟨rep, hrun, _, hgr⟩ := uf_some_J (nFaces (srcN x)) (fixedL (srcN x)) (retainedPairs (srcN x) e0)
      (fun q hq => ⟨(retained_label _ hN e0 q hq).1, (retained_label _ hN e0 q hq).2.1⟩)
      (partsN (srcN x)) (uf_N (srcN x) hN)
    have hres := wvalid_of_bridge m (srcN x) (retainedPairs (srcN x) e0) (fixedL (srcN x)) rep part hv
      (fun f hf => by rw [hlen]; exact actIdx_lt _ f hf) hinj (facePair_nodup _ m hmd)
      (fun q hq => by
        obtain ⟨h1, h2, ℓ, hℓ, hiff⟩ := retained_label _ hN e0 q hq
        exact body_edge_of_label H x src hx m hmd q ℓ hℓ h1 h2 hiff)
      (fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1) (fixedL_nodup _)
      (fun q hq => by
        unfold retainedPairs at hq
        have := (List.mem_filter.mp hq).2
        simp only [Bool.and_eq_true, List.contains_iff_mem] at this
        exact this)
      hrun (by rw [← hgr]; exact hp) (part_count (srcN x) hN part hp)
    exact hres

/-- **The combinatorial half of `hX2` for every valid input** (conditional on Theorem V only). -/
theorem comb_valid (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) :
    ∀ x src, BinarySource.parse x=some src → ∃ parts, WComb (srcN x) e0 parts ∧
      ∀ part, part∈parts → WValid (meshOf (Con.bodyData H x)) (srcN x) e0 part :=
  fun x src hx => ⟨partsN (srcN x), wcomb_valid x src hx, fun part hp => wvalid_body H hV x src hx part hp⟩

/-- **CANB's `hX2` from Theorem V and `WGeom` of the two explicit canonical parts.** -/
theorem x2_of_wgeom (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H))
    (hG : ∀ x src, BinarySource.parse x=some src → ∀ part, part∈partsN (srcN x) →
      WGeom (meshOf (Con.bodyData H x)) (srcN x) e0 part) :
    ∀ x src, BinarySource.parse x=some src → x2 (meshOf (Con.bodyData H x)) (srcN x) e0=true :=
  propW_of_obligations H (fun x src hx => ⟨partsN (srcN x), wcomb_valid x src hx,
    fun part hp => ⟨wvalid_body H hV x src hx part hp, hG x src hx part hp⟩⟩)

end ConvexUnfolding.SectionI.PropW.BodyView
