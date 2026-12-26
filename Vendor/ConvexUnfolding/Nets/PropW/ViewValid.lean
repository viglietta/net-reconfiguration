module

public import ConvexUnfolding.Nets.PropW.TreeCert
public import ConvexUnfolding.Development.MaskTreeBridge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Validity of an open assembly view (`WValid`), generic part

Module `ConvexUnfolding.Nets.PropW.ViewValid`, namespace `ConvexUnfolding.SectionI.PropW.ViewValid`.

EXT's `viewMesh m N ps part` is the open sub-mesh of `m` on the actual faces
`A = viewFaces N part`, with the body edges between faces of `A` (reindexed into `A`) and the
mask `isRetained N ps`. Proved here, for any mesh `m` and any vertex map (here `actIdx N`):

* `meshValid_view`: `MeshValid m`, `A` nonempty and inside the faces of `m` give `MeshValid` of
  the view (areas, area certificates and corner identities are inherited; reindexing by
  `A.idxOf` is injective on `A`);
* `adjacent_view`: a body edge between two faces of `A` whose mask bit is set is a retained
  adjacency of the view;
* `count_view`: the number of retained view edges equals the length of any duplicate-free list
  `Q` whose members are exactly the unordered face pairs of the retained edges between faces of
  `A`, provided distinct body edges join distinct unordered face pairs;
* **`wvalid_of_bridge`**: `MeshValid` and `RouteValid` (of the inherited BFS `traversal`) of the
  view of one Python part, from: `MeshValid m`; the vertex map `actIdx N` injective into the faces
  of `m`; distinct edges of `m` join distinct face pairs; every retained pair is realised by a body
  edge between the images of its faces; Python `tree_parts` succeeded with this part; and the
  per-part forest count `#(pairs inside the part) + 1 = #part`.

Nothing about the constructor body is assumed here (see `ConvexUnfolding.Nets.PropW.BodyView`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.ViewValid

open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode (Adj adj_symm)
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Ext (edgeIn isRetained viewFaces viewMesh actIdx nFaces)
open ConvexUnfolding.SectionI.PropW.TreeCert

/-- Reindexing of a body edge into the view faces `A`. -/
def reidx (A : List Nat) (E : Edge) : Edge := { E with face0 := A.idxOf E.face0, face1 := A.idxOf E.face1 }

/-- The open view on the actual faces `A` with mask function `g`. -/
def viewOf (m : Mesh) (A : List Nat) (g : Edge → Bool) : Mesh × List Bool :=
  (⟨A.map (faceAt m), (m.edges.filter (edgeIn A)).map (reidx A)⟩, (m.edges.filter (edgeIn A)).map g)

theorem viewMesh_eq (m : Mesh) (N : Nat) (ps : List (Nat × Nat)) (part : List Nat) :
    viewMesh m N ps part=viewOf m (viewFaces N part) (isRetained N ps) := rfl

theorem getD_eq_getElem' {α : Type} (l : List α) (i : Nat) (d : α) (h : i<l.length) : l.getD i d=l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem faceAt_view (m : Mesh) (A : List Nat) (g : Edge → Bool) (i : Nat) (hi : i<A.length) :
    faceAt (viewOf m A g).1 i=faceAt m A[i] := by
  show (A.map (faceAt m)).getD i defaultFace=_
  rw [getD_eq_getElem' _ _ _ (by simpa using hi), List.getElem_map]

theorem faceAt_view_idx (m : Mesh) (A : List Nat) (g : Edge → Bool) (a : Nat) (ha : a∈A) :
    faceAt (viewOf m A g).1 (A.idxOf a)=faceAt m a := by
  rw [faceAt_view m A g _ (List.idxOf_lt_length_of_mem ha), List.getElem_idxOf]

theorem idxOf_inj (A : List Nat) (a b : Nat) (ha : a∈A) (hb : b∈A) (h : A.idxOf a=A.idxOf b) : a=b := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  simp only [h] at h1
  exact h1.symm.trans h2

theorem edgeIn_mem (A : List Nat) (E : Edge) (h : edgeIn A E=true) : E.face0∈A ∧ E.face1∈A := by
  unfold edgeIn at h
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact h

theorem edgeAt_view (m : Mesh) (A : List Nat) (g : Edge → Bool) (k : Nat)
    (hk : k<(m.edges.filter (edgeIn A)).length) :
    edgeAt (viewOf m A g).1 k=reidx A (m.edges.filter (edgeIn A))[k] := by
  show ((m.edges.filter (edgeIn A)).map (reidx A)).getD k defaultEdge=_
  rw [getD_eq_getElem' _ _ _ (by simpa using hk), List.getElem_map]

theorem mask_view (m : Mesh) (A : List Nat) (g : Edge → Bool) (k : Nat)
    (hk : k<(m.edges.filter (edgeIn A)).length) :
    (viewOf m A g).2.getD k false=g (m.edges.filter (edgeIn A))[k] := by
  show ((m.edges.filter (edgeIn A)).map g).getD k false=_
  rw [getD_eq_getElem' _ _ _ (by simpa using hk), List.getElem_map]

theorem edgeValid_mem (m : Mesh) (hm : MeshValid m) (E : Edge) (hE : E∈m.edges) : EdgeValid m E := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
  have := hm.2.2 k hk
  rwa [edgeAt, getD_eq_getElem' _ _ _ hk] at this

/-- **The view of a valid mesh is valid.** -/
theorem meshValid_view (m : Mesh) (A : List Nat) (g : Edge → Bool) (hm : MeshValid m)
    (hA : ∀ a, a∈A → a<m.faces.length) (hne : 0<A.length) : MeshValid (viewOf m A g).1 := by
  have hfl : (viewOf m A g).1.faces.length=A.length := by simp [viewOf]
  refine ⟨by rw [hfl]; exact hne, fun i hi => ?_, fun e he => ?_⟩
  · rw [hfl] at hi
    rw [faceAt_view m A g i hi]
    exact hm.2.1 _ (hA _ (List.getElem_mem hi))
  · have he' : e<(m.edges.filter (edgeIn A)).length := by simpa [viewOf] using he
    rw [edgeAt_view m A g e he']
    have hmem := List.getElem_mem he'
    have hin := edgeIn_mem A _ (List.mem_filter.mp hmem).2
    have hv := edgeValid_mem m hm _ (List.mem_filter.mp hmem).1
    generalize (m.edges.filter (edgeIn A))[e]=E at hin hv
    obtain ⟨_, _, hne', hl0, hl1, hc0, hc1⟩ := hv
    refine ⟨?_, ?_, ?_, hl0, hl1, ?_, ?_⟩
    · show A.idxOf E.face0<_; rw [hfl]; exact List.idxOf_lt_length_of_mem hin.1
    · show A.idxOf E.face1<_; rw [hfl]; exact List.idxOf_lt_length_of_mem hin.2
    · show A.idxOf E.face0≠A.idxOf E.face1
      exact fun h => hne' (idxOf_inj A _ _ hin.1 hin.2 h)
    · show spatialCorner (faceAt (viewOf m A g).1 (A.idxOf E.face0)).triangle E.left0=
        spatialCorner (faceAt (viewOf m A g).1 (A.idxOf E.face1)).triangle E.left1
      rw [faceAt_view_idx m A g _ hin.1, faceAt_view_idx m A g _ hin.2]; exact hc0
    · show spatialCorner (faceAt (viewOf m A g).1 (A.idxOf E.face0)).triangle E.right0=
        spatialCorner (faceAt (viewOf m A g).1 (A.idxOf E.face1)).triangle E.right1
      rw [faceAt_view_idx m A g _ hin.1, faceAt_view_idx m A g _ hin.2]; exact hc1

/-- A retained body edge between faces of `A` is a retained adjacency of the view. -/
theorem adjacent_view (m : Mesh) (A : List Nat) (g : Edge → Bool) (E : Edge) (hE : E∈m.edges)
    (h0 : E.face0∈A) (h1 : E.face1∈A) (hg : g E=true) :
    Adjacent (viewOf m A g).1 (viewOf m A g).2 (A.idxOf E.face0) (A.idxOf E.face1) := by
  have hEs : E∈m.edges.filter (edgeIn A) := by
    refine List.mem_filter.mpr ⟨hE, ?_⟩
    unfold edgeIn
    simp only [Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨h0, h1⟩
  obtain ⟨k, hk, hkE⟩ := List.getElem_of_mem hEs
  refine ⟨k, by simpa [viewOf] using hk, ?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [mask_view m A g k hk, hkE]; exact hg
  · rw [edgeAt_view m A g k hk, hkE]; rfl
  · rw [edgeAt_view m A g k hk, hkE]; rfl

theorem adjacent_symm' (msh : Mesh) (mk : List Bool) (u v : Nat) (h : Adjacent msh mk u v) :
    Adjacent msh mk v u := by
  obtain ⟨ei, he, hb, h|h⟩ := h
  · exact ⟨ei, he, hb, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨ei, he, hb, Or.inl ⟨h.2, h.1⟩⟩

/-- Unordered face pair of an edge. -/
def facePair (E : Edge) : Nat × Nat := unord (E.face0, E.face1)

/-- **Counting the retained view edges.** -/
theorem count_view (m : Mesh) (A : List Nat) (g : Edge → Bool) (Q : List (Nat × Nat))
    (hnd1 : (m.edges.map facePair).Nodup) (hnd2 : Q.Nodup)
    (hmem : ∀ x, (∃ E, E∈m.edges ∧ edgeIn A E=true ∧ g E=true ∧ facePair E=x) ↔ x∈Q) :
    (viewOf m A g).2.count true=Q.length := by
  show ((m.edges.filter (edgeIn A)).map g).count true=_
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  have hfg : (m.edges.filter (edgeIn A)).filter ((fun x => x==true) ∘ g)=
      (m.edges.filter (edgeIn A)).filter g := by
    apply List.filter_congr; intro x _; simp [Function.comp]
  rw [hfg]
  have hsub : ((m.edges.filter (edgeIn A)).filter g).Sublist m.edges :=
    (List.filter_sublist).trans List.filter_sublist
  have hnd : (((m.edges.filter (edgeIn A)).filter g).map facePair).Nodup :=
    (hsub.map facePair).nodup hnd1
  have hperm : (((m.edges.filter (edgeIn A)).filter g).map facePair).Perm Q := by
    rw [List.perm_ext_iff_of_nodup hnd hnd2]
    intro x
    rw [← hmem x]
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨E, ⟨⟨hE, hA⟩, hg⟩, rfl⟩; exact ⟨E, hE, hA, hg, rfl⟩
    · rintro ⟨E, hE, hA, hg, rfl⟩; exact ⟨E, ⟨⟨hE, hA⟩, hg⟩, rfl⟩
  rw [← hperm.length_eq, List.length_map]

/-- **Route validity of the view** from connectivity and the tree count. -/
theorem routeValid_view (m : Mesh) (A : List Nat) (g : Edge → Bool) (hv : MeshValid (viewOf m A g).1)
    (hc : MaskConnected (viewOf m A g).1 (viewOf m A g).2)
    (hcount : (viewOf m A g).2.count true+1=A.length) :
    RouteValid (viewOf m A g).1 (viewOf m A g).2 (traversal (viewOf m A g).1 (viewOf m A g).2) :=
  traversal_valid_of_connected _ _ hv (by simp [viewOf]) hc (by simpa [viewOf] using hcount)

/-! ### `WValid` from the bridge facts -/

theorem nodup_map_of_inj {α β : Type} (G : α → β) (l : List α) (hl : l.Nodup)
    (hinj : ∀ a b, a∈l → b∈l → G a=G b → a=b) : (l.map G).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact hl.imp_of_mem (fun ha hb hab he => hab (hinj _ _ ha hb he))

theorem unord_cases (p : Nat × Nat) :
    ((unord p).1=p.1 ∧ (unord p).2=p.2) ∨ ((unord p).1=p.2 ∧ (unord p).2=p.1) := by
  obtain ⟨a, b⟩ := p
  simp only [unord, Nat.min_def, Nat.max_def]
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **`WValid` for one Python part, from the bridge facts.** -/
theorem wvalid_of_bridge (m : Mesh) (N : Nat) (ps : List (Nat × Nat)) (Vl : List Nat)
    (rep : List Nat) (part : List Nat)
    (hm : MeshValid m)
    (hτ : ∀ f, f<nFaces N → actIdx N f<m.faces.length)
    (hτinj : ∀ f f', f<nFaces N → f'<nFaces N → actIdx N f=actIdx N f' → f=f')
    (huniq : (m.edges.map facePair).Nodup)
    (hex : ∀ q, q∈ps → ∃ E, E∈m.edges ∧ facePair E=unord (actIdx N q.1, actIdx N q.2))
    (hVl : ∀ v, v∈Vl → v<nFaces N) (hVnd : Vl.Nodup) (hps : ∀ q, q∈ps → q.1∈Vl ∧ q.2∈Vl)
    (huf : ufRun (List.range (nFaces N)) ps=some rep) (hpart : part∈ufGroups Vl rep)
    (hcount : (ps.filter (fun q => part.contains q.1 && part.contains q.2)).length+1=part.length) :
    MeshValid (viewMesh m N ps part).1 ∧
      RouteValid (viewMesh m N ps part).1 (viewMesh m N ps part).2
        (traversal (viewMesh m N ps part).1 (viewMesh m N ps part).2) := by
  rw [viewMesh_eq]
  have hpsn : ∀ q, q∈ps → q.1<nFaces N ∧ q.2<nFaces N :=
    fun q hq => ⟨hVl _ (hps q hq).1, hVl _ (hps q hq).2⟩
  have hJ := uf_some_inv (nFaces N) ps hpsn rep huf
  obtain ⟨r, hrV, hpe⟩ := part_shape Vl rep part hpart
  have hsubV : ∀ f, f∈part → f∈Vl := by
    intro f hf; rw [hpe] at hf; exact (List.mem_filter.mp hf).1
  have hrp : r∈part := by rw [hpe]; exact List.mem_filter.mpr ⟨hrV, by simp⟩
  have hpnd : part.Nodup := by rw [hpe]; exact hVnd.filter _
  generalize hA : viewFaces N part=A
  have hperm : A.Perm (part.map (actIdx N)) := by rw [← hA]; exact List.mergeSort_perm _ _
  have hmemA : ∀ a, a∈A ↔ ∃ f, f∈part ∧ actIdx N f=a := by
    intro a; rw [hperm.mem_iff, List.mem_map]
  have hτA : ∀ f, f∈part → actIdx N f∈A := fun f hf => (hmemA _).mpr ⟨f, hf, rfl⟩
  have hinjP : ∀ f f', f∈part → f'∈part → actIdx N f=actIdx N f' → f=f' :=
    fun f f' hf hf' h => hτinj f f' (hVl _ (hsubV f hf)) (hVl _ (hsubV f' hf')) h
  have hAnd : A.Nodup := hperm.nodup_iff.mpr (nodup_map_of_inj _ _ hpnd hinjP)
  have hAlen : A.length=part.length := by rw [hperm.length_eq, List.length_map]
  have hAin : ∀ a, a∈A → a<m.faces.length := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := (hmemA a).mp ha
    exact hτ f (hVl _ (hsubV f hf))
  -- recovering a part face from its image
  have hback : ∀ f, f<nFaces N → actIdx N f∈A → f∈part := by
    intro f hfn hfA
    obtain ⟨f', hf', he⟩ := (hmemA _).mp hfA
    rw [hτinj f' f (hVl _ (hsubV f' hf')) hfn he] at hf'
    exact hf'
  have hv := meshValid_view m A (isRetained N ps) hm hAin (by rw [hAlen]; exact List.length_pos_of_mem hrp)
  -- the tree count
  let Qp := ps.filter (fun q => part.contains q.1 && part.contains q.2)
  let G : Nat × Nat → Nat × Nat := fun p => unord (actIdx N p.1, actIdx N p.2)
  have hGu : ∀ q, G q=G (unord q) := by
    intro q
    apply (unord_eq_iff _ _).mpr
    rcases unord_cases q with ⟨h1, h2⟩|⟨h1, h2⟩
    · left; simp [h1, h2]
    · right; simp [h1, h2]
  obtain ⟨hnd, _⟩ := uf_unord_nodup (nFaces N) ps hpsn rep huf
  have hQpu : (Qp.map unord).Nodup := ((List.filter_sublist).map unord).nodup hnd
  have hQ : (Qp.map G).Nodup := by
    have e : Qp.map G=(Qp.map unord).map G := by
      rw [List.map_map]; apply List.map_congr_left; intro q _; exact hGu q
    rw [e]
    apply nodup_map_of_inj _ _ hQpu
    intro a b ha hb he
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    have ha'' := hpsn a' (List.mem_filter.mp ha').1
    have hb'' := hpsn b' (List.mem_filter.mp hb').1
    rw [← hGu, ← hGu] at he
    apply (unord_eq_iff _ _).mpr
    rcases (unord_eq_iff _ _).mp he with ⟨h1, h2⟩|⟨h1, h2⟩
    · exact Or.inl ⟨hτinj _ _ ha''.1 hb''.1 h1, hτinj _ _ ha''.2 hb''.2 h2⟩
    · exact Or.inr ⟨hτinj _ _ ha''.1 hb''.2 h1, hτinj _ _ ha''.2 hb''.1 h2⟩
  have hcnt : (viewOf m A (isRetained N ps)).2.count true=(Qp.map G).length := by
    apply count_view m A _ _ huniq hQ
    intro x
    constructor
    · rintro ⟨E, hE, hin, hg, rfl⟩
      obtain ⟨h0, h1⟩ := edgeIn_mem A E hin
      unfold isRetained at hg
      obtain ⟨q, hq, hqE⟩ := List.any_eq_true.mp hg
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hqE
      have hqn := hpsn q hq
      have hq1 : q.1∈part := hback _ hqn.1 (by rcases hqE with ⟨h, _⟩|⟨h, _⟩ <;> rw [h] <;> assumption)
      have hq2 : q.2∈part := hback _ hqn.2 (by rcases hqE with ⟨_, h⟩|⟨_, h⟩ <;> rw [h] <;> assumption)
      refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, ?_⟩
      · simp only [Bool.and_eq_true, List.contains_iff_mem]; exact ⟨hq1, hq2⟩
      · show unord (actIdx N q.1, actIdx N q.2)=unord (E.face0, E.face1)
        apply (unord_eq_iff _ _).mpr
        rcases hqE with ⟨h1, h2⟩|⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    · intro hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hqps, hqin⟩ := List.mem_filter.mp hq
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hqin
      obtain ⟨E, hE, hEq⟩ := hex q hqps
      have hc := (unord_eq_iff _ _).mp hEq
      refine ⟨E, hE, ?_, ?_, hEq⟩
      · unfold edgeIn
        simp only [Bool.and_eq_true, List.contains_iff_mem]
        rcases hc with ⟨h1, h2⟩|⟨h1, h2⟩ <;> (simp only at h1 h2; rw [h1, h2])
        · exact ⟨hτA _ hqin.1, hτA _ hqin.2⟩
        · exact ⟨hτA _ hqin.2, hτA _ hqin.1⟩
      · unfold isRetained
        apply List.any_eq_true.mpr
        refine ⟨q, hqps, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases hc with ⟨h1, h2⟩|⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
  have hcount' : (viewOf m A (isRetained N ps)).2.count true+1=A.length := by
    rw [hcnt, List.length_map, hAlen]; exact hcount
  -- connectivity
  have hconn : MaskConnected (viewOf m A (isRetained N ps)).1 (viewOf m A (isRetained N ps)).2 := by
    let T : Nat → Nat → Prop := fun a b => Adjacent (viewOf m A (isRetained N ps)).1
      (viewOf m A (isRetained N ps)).2 (A.idxOf (actIdx N a)) (A.idxOf (actIdx N b))
    have hT : ∀ a b, a∈part → b∈part → Adj ps a b → T a b := by
      intro a b ha hb hab
      have key : ∀ q, q∈ps → ((q.1=a ∧ q.2=b) ∨ (q.1=b ∧ q.2=a)) → T a b := by
        intro q hq hqab
        obtain ⟨E, hE, hEq⟩ := hex q hq
        have hret : isRetained N ps E=true := by
          unfold isRetained
          apply List.any_eq_true.mpr
          refine ⟨q, hq, ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rcases (unord_eq_iff _ _).mp hEq with ⟨h1, h2⟩|⟨h1, h2⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
        have hf : (E.face0=actIdx N a ∧ E.face1=actIdx N b) ∨ (E.face0=actIdx N b ∧ E.face1=actIdx N a) := by
          have hu := (unord_eq_iff _ _).mp hEq
          simp only at hu
          rcases hqab with ⟨e1, e2⟩|⟨e1, e2⟩ <;> rw [e1, e2] at hu
          · exact hu
          · exact hu.symm
        rcases hf with ⟨h1, h2⟩|⟨h1, h2⟩
        · have := adjacent_view m A _ E hE (by rw [h1]; exact hτA _ ha) (by rw [h2]; exact hτA _ hb) hret
          rw [h1, h2] at this; exact this
        · have := adjacent_view m A _ E hE (by rw [h1]; exact hτA _ hb) (by rw [h2]; exact hτA _ ha) hret
          rw [h1, h2] at this; exact adjacent_symm' _ _ _ _ this
      rcases hab with h|h
      · exact key _ h (Or.inl ⟨rfl, rfl⟩)
      · exact key _ h (Or.inr ⟨rfl, rfl⟩)
    have hR := part_reach (nFaces N) Vl ps rep hJ hVl hps part hpart T hT
    intro j hj
    have hj' : j<A.length := by simpa [viewOf] using hj
    have h0 : 0<A.length := by rw [hAlen]; exact List.length_pos_of_mem hrp
    obtain ⟨f0, hf0, he0⟩ := (hmemA _).mp (List.getElem_mem h0)
    obtain ⟨fj, hfj, hej⟩ := (hmemA _).mp (List.getElem_mem hj')
    have hpath := reach_image (fun a => A.idxOf (actIdx N a)) (R := T)
      (T := Adjacent (viewOf m A (isRetained N ps)).1 (viewOf m A (isRetained N ps)).2)
      (fun u v h => Or.inl h) (hR f0 fj hf0 hfj)
    simp only [he0, hej, List.Nodup.idxOf_getElem hAnd] at hpath
    exact hpath
  exact ⟨hv, routeValid_view m A _ hv hconn hcount'⟩

end ConvexUnfolding.SectionI.PropW.ViewValid
