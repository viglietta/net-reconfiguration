module

public import ConvexUnfolding.Nets.Strong.NGForward
public import ConvexUnfolding.Nets.Strong.BodyCorners
public import ConvexUnfolding.Nets.PropW.BodyView
public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Nets.Exterior.AsmRelabel

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `AsmMatchSpec` for the constructed body, hence `NGForwardSpec` from the weak U(a)

Module `ConvexUnfolding.Nets.Strong.AsmMatch`,
namespace `ConvexUnfolding.SectionI.Strong.AsmMatch`.

Proved (no hypothesis beyond Theorem V's specification `TheoremVSpec (Con.bodyData H)`):

* `ufTreeParts_sublist`, `asmData_mem`: every assembly of `Ext.asmData N e` is
  `(viewFaces N part, R)` with `part` a sublist of `fixedL N` and `R` the retained pairs in actual
  numbering;
* `src_fixed`: for `N ≥ 2`, the only source-internal label whose two faces are both fixed is
  `srcEdge 0 = (2,285)`, with faces `0, 1` (= `hinge20 N`); this is false for `N = 1`
  (script check the reference program), and the body has `N = srcN x = 3·triples ≥ 3`;
* `srcWord_bit0`: the forward source word always retains the rung `X2A_0`;
* `facet_two_labels`: two distinct facets of a body mesh share at most one edge label;
* **`asmMatch_body`**: `NGForward.AsmMatchSpec (fun x => meshOf (Con.bodyData H x))`, i.e. every
  assembly of a decoded `e` is duplicate-free, inside the mesh, and its view's retained pairs are
  exactly the forward-mask-retained body edges inside it (`ViewMatches`). The weak-acceptance
  hypothesis of `AsmMatchSpec` is not used;
* **`ngForward_body`**: `Hyp.NGForwardSpec` for the body mesh from EXT's `h1`, `hasm`, the
  contract's `hParse`, FIB's weak `UaForwardSpec` and `TheoremVSpec` (via SL3's
  `ngForward_of_matches` and `body_cornersDistinct`).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.AsmMatch

open Complexity
open ConvexUnfolding.MaskAdapter (Mesh Edge MeshValid EdgeValid edgeAt)
open ConvexUnfolding.BinaryTarget (FacetLabel containsVertex edgeLabels faceLabels meshFromData incident)
open ConvexUnfolding.SectionG.SourcePatchDual (bit patchEnds patchEnds_explicit)
open ConvexUnfolding.SectionG.SourcePatchLabels (Corner)
open ConvexUnfolding.SectionG.LabelGluing (glue bit_ofFn)
open ConvexUnfolding.SectionG.DoubletClassification (srcWord goodBlock pinned)
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA edgeInA isRetA)
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.CanB (FF)
open ConvexUnfolding.SectionI.Interface (W srcN meshOf TheoremVSpec layoutOf)
open ConvexUnfolding.SectionI.Strong.Restrict (ViewMatches)
open ConvexUnfolding.SectionI.PropW.BodyView
open ConvexUnfolding.SectionI.PropW.ViewValid (getD_eq_getElem')

/-! ### 1. Assemblies are parts of the fixed faces -/

theorem ufTreeParts_sublist (n : Nat) (Vl : List Nat) (es : List (Nat × Nat)) (parts : List (List Nat))
    (h : ufTreeParts n Vl es=some parts) (part : List Nat) (hp : part∈parts) : part.Sublist Vl := by
  unfold ufTreeParts at h
  cases hr : ufRun (List.range n) es with
  | none => rw [hr] at h; cases h
  | some rep =>
    rw [hr] at h
    cases h
    unfold ufGroups at hp
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hp
    exact List.filter_sublist

theorem asmData_mem (N : Nat) (e : List Bool) (l : List (List Nat × List (Nat × Nat)))
    (hl : Ext.asmData N e=some l) (d : List Nat × List (Nat × Nat)) (hd : d∈l) :
    ∃ part, part.Sublist (fixedL N) ∧
      d=(viewFaces N part, (retainedPairs N e).map (fun q => (actIdx N q.1, actIdx N q.2))) := by
  unfold Ext.asmData at hl
  dsimp only at hl
  cases hu : ufTreeParts (nFaces N) (fixedL N) (retainedPairs N e) with
  | none => rw [hu] at hl; cases hl
  | some parts =>
    rw [hu] at hl
    simp only at hl
    split at hl
    · cases hl
      obtain ⟨part, hp, rfl⟩ := List.mem_map.mp hd
      exact ⟨part, ufTreeParts_sublist _ _ _ _ hu part hp, rfl⟩
    · cases hl

theorem mem_fixedL (N g : Nat) : g∈fixedL N ↔ g<nFaces N ∧ (g=0 ∨ g=1 ∨ g=2*N ∨ 2*N+1≤g) := by
  unfold fixedL
  simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, ((h|h)|h)|h⟩ <;> omega
  · rintro ⟨h1, h|h|h|h⟩ <;> omega

/-! ### 2. Source labels between fixed faces -/

/-- For `N ≥ 2` the only source-internal label with both faces fixed is the rung `(2,285)`. -/
theorem src_fixed (N i k g0 g1 : Nat) (hN : 2≤N) (hi : i<N) (hk : k<3)
    (h0 : g0=0 ∨ g0=1 ∨ g0=2*N ∨ 2*N+1≤g0) (h1 : g1=0 ∨ g1=1 ∨ g1=2*N ∨ 2*N+1≤g1) (hne : g0≠g1)
    (hc0 : g0=(patchEnds N i k).1 ∨ g0=(patchEnds N i k).2)
    (hc1 : g1=(patchEnds N i k).1 ∨ g1=(patchEnds N i k).2) :
    i=0 ∧ k=0 ∧ ((g0=0 ∧ g1=1) ∨ (g0=1 ∧ g1=0)) := by
  rw [patchEnds_explicit N i k hi] at hc0 hc1
  by_cases hk0 : k=0
  · simp only [hk0, ite_true] at hc0 hc1; omega
  · by_cases hk1 : k=1
    · simp only [hk1, ite_true, show (1:Nat)≠0 from by decide, ite_false] at hc0 hc1; omega
    · simp only [hk0, hk1, ite_false] at hc0 hc1
      by_cases hiN : i+1<N
      · simp only [hiN, ite_true] at hc0 hc1; omega
      · simp only [hiN, ite_false] at hc0 hc1; omega

theorem srcWord_bit0 (s b : Bool) (ss bs : List Bool) : bit (srcWord (s::ss) (b::bs)) 0=true := by
  cases s <;> rfl

/-! ### 3. Facets of a body mesh -/

section Facets
variable (d : BinaryTarget.Data) (m : Mesh) (hm : meshFromData d=some m)
include hm

/-- Two distinct facets of a mesh built by `meshFromData` share at most one edge label. -/
theorem facet_two_labels (u v : Nat) (hu : u<(faceLabels d).length) (hv : v<(faceLabels d).length)
    (huv : u≠v) (ℓ ℓ' : Nat × Nat) (hne : ℓ≠ℓ') (hl : ℓ.1<ℓ.2) (hl' : ℓ'.1<ℓ'.2)
    (hu1 : containsVertex ((faceLabels d).getD u ⟨0,0,0⟩) ℓ.1=true)
    (hu2 : containsVertex ((faceLabels d).getD u ⟨0,0,0⟩) ℓ.2=true)
    (hu3 : containsVertex ((faceLabels d).getD u ⟨0,0,0⟩) ℓ'.1=true)
    (hu4 : containsVertex ((faceLabels d).getD u ⟨0,0,0⟩) ℓ'.2=true)
    (hv1 : containsVertex ((faceLabels d).getD v ⟨0,0,0⟩) ℓ.1=true)
    (hv2 : containsVertex ((faceLabels d).getD v ⟨0,0,0⟩) ℓ.2=true)
    (hv3 : containsVertex ((faceLabels d).getD v ⟨0,0,0⟩) ℓ'.1=true)
    (hv4 : containsVertex ((faceLabels d).getD v ⟨0,0,0⟩) ℓ'.2=true) : False := by
  rw [getD_eq_getElem' _ _ _ hu] at hu1 hu2 hu3 hu4
  rw [getD_eq_getElem' _ _ _ hv] at hv1 hv2 hv3 hv4
  have sU := facets_strict d m hm _ (List.getElem_mem hu)
  have sV := facets_strict d m hm _ (List.getElem_mem hv)
  have pU1 := (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ sU.1 sU.2 _).mpr ⟨hl, hu1, hu2⟩
  have pU2 := (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ sU.1 sU.2 _).mpr ⟨hl', hu3, hu4⟩
  have pV1 := (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ sV.1 sV.2 _).mpr ⟨hl, hv1, hv2⟩
  have pV2 := (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ sV.1 sV.2 _).mpr ⟨hl', hv3, hv4⟩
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
  rw [← List.Nodup.idxOf_getElem hnd u hu, ← List.Nodup.idxOf_getElem hnd v hv, heqf]

end Facets

/-! ### 4. The body mesh: edges, labels and carriers -/

section Body
variable (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
  (m : Mesh) (hmd : meshFromData (Con.bodyData H x)=some m)
include hx hmd

theorem body_edgeLabels : edgeLabels (faceLabels (Con.bodyData H x))=fullLabels (srcN x) := by
  have hN : 1≤srcN x := by
    rw [ConvexUnfolding.SectionI.Interface.srcN_of_parse hx]; exact ExteriorCount.nSrc_pos x src hx
  obtain ⟨hhull, _, _, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition _ m hmd
  exact ConvexUnfolding.SectionI.CanB.edgeLabels_eq _ m hmd _ hN
    (ConvexUnfolding.SectionI.CanB.facesRealise_of_perm _ _
      (ConvexUnfolding.HullFacetUniqueness.hullFacets_nodup _ _ hhull)
      (ConvexUnfolding.SectionI.CanB.faceLabels_bodyData_perm H x src hx))

theorem body_edges_length : m.edges.length=2697+3*srcN x := by
  rw [edges_length _ m hmd, body_edgeLabels H x src hx m hmd, fullLabels_length]

/-- `hasEdge` on a face of the full mesh is containment in its body facet. -/
theorem hasEdge_facet (f : Nat) (hf : f<nFaces (srcN x)) (ℓ : Nat × Nat) (hl : ℓ.1<ℓ.2) :
    hasEdge (FF (srcN x) f) ℓ=true ↔
      (containsVertex ((faceLabels (Con.bodyData H x)).getD (actIdx (srcN x) f) ⟨0,0,0⟩) ℓ.1=true ∧
       containsVertex ((faceLabels (Con.bodyData H x)).getD (actIdx (srcN x) f) ⟨0,0,0⟩) ℓ.2=true) := by
  obtain ⟨_, _, _, hget⟩ := body_faces H x src hx m hmd
  rw [hget f hf, contains_toFL, contains_toFL, ConvexUnfolding.SectionI.CanB.hasEdge_iff_corners _ _ hl]

/-- **The carriers of a body edge.** The faces of the full mesh carrying the label of the edge at
sorted position `k` are exactly the preimages of its two faces. -/
theorem edge_carriers (k : Nat) (hk : k<m.edges.length) :
    ((fullLabels (srcN x)).getD k (0,0)).1<((fullLabels (srcN x)).getD k (0,0)).2 ∧
    ∀ f, f<nFaces (srcN x) → (hasEdge (FF (srcN x) f) ((fullLabels (srcN x)).getD k (0,0))=true ↔
      (actIdx (srcN x) f=(edgeAt m k).face0 ∨ actIdx (srcN x) f=(edgeAt m k).face1)) := by
  obtain ⟨hlen, _, _, _⟩ := body_faces H x src hx m hmd
  have hEL := body_edgeLabels H x src hx m hmd
  have hinc := edge_incident _ m hmd k hk
  rw [hEL] at hinc
  have hkl : k<(fullLabels (srcN x)).length := by
    rw [fullLabels_length, ← body_edges_length H x src hx m hmd]; exact hk
  have hmem : (fullLabels (srcN x)).getD k (0,0)∈edgeLabels (faceLabels (Con.bodyData H x)) := by
    rw [hEL, getD_eq_getElem' _ _ _ hkl]; exact List.getElem_mem hkl
  have hl := label_lt _ m hmd _ hmem
  refine ⟨hl, fun f hf => ?_⟩
  have hfl : (faceLabels (Con.bodyData H x)).length=nFaces (srcN x) := by
    obtain ⟨_, hfaces, _, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition _ m hmd
    rw [← hlen, hfaces, List.length_map]; exact List.length_map _
  have hedge : edgeAt m k=m.edges[k] := getD_eq_getElem' _ _ _ hk
  rw [hasEdge_facet H x src hx m hmd f hf _ hl, hedge]
  have h2 : actIdx (srcN x) f∈incident (faceLabels (Con.bodyData H x)) ((fullLabels (srcN x)).getD k (0,0)) ↔
      (actIdx (srcN x) f=m.edges[k].face0 ∨ actIdx (srcN x) f=m.edges[k].face1) := by
    rw [hinc]; simp
  rw [← h2, ConvexUnfolding.HullEdgeIncidence.mem_incident_iff, hfl]
  exact ⟨fun h => ⟨actIdx_lt _ f hf, h⟩, fun h => h.2⟩

end Body

/-! ### 5. `AsmMatchSpec` for the body -/

theorem recover_ne_nil (σ : List Bool) (h : 3≤σ.length) :
    ∃ b r, ConvexUnfolding.CountingSimplePadding.recover σ=b::r := by
  match σ, h with
  | _::b::_::rest, _ => exact ⟨b, _, rfl⟩

/-- **The view of every assembly matches the forward mask on the body.** -/
theorem viewMatches_body (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (m : Mesh) (hmd : meshFromData (Con.bodyData H x)=some m)
    (e s : List Bool) (hs : bit s 0=true) (part : List Nat) (hpart : part.Sublist (fixedL (srcN x))) :
    ViewMatches m (glue m.edges.length (posLabel (srcN x)) e s) (viewFaces (srcN x) part)
      ((retainedPairs (srcN x) e).map (fun q => (actIdx (srcN x) q.1, actIdx (srcN x) q.2))) := by
  intro ei hei hin
  have hN3 : 3≤srcN x := by
    rw [ConvexUnfolding.SectionI.Interface.srcN_of_parse hx]
    have := ExteriorCount.nSrc_pos x src hx; unfold ExteriorCount.nSrc at this; omega
  generalize hN : srcN x=N at hN3 hpart hin ⊢
  obtain ⟨hlen, hinj, _, _⟩ := body_faces H x src hx m hmd
  rw [hN] at hlen hinj
  obtain ⟨hl, hcar⟩ := edge_carriers H x src hx m hmd ei hei
  rw [hN] at hl hcar
  obtain ⟨_, _, _, hval⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition _ m hmd
  have huv : (edgeAt m ei).face0≠(edgeAt m ei).face1 := (hval.2.2 ei hei).2.2.1
  -- the two faces of the edge are images of fixed faces of the part
  have hmemA : ∀ a, a∈viewFaces N part → ∃ g, g∈fixedL N ∧ actIdx N g=a := by
    intro a ha
    unfold viewFaces at ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp ha)
    exact ⟨g, hpart.subset hg, rfl⟩
  simp only [edgeInA, Bool.and_eq_true, List.contains_iff_mem] at hin
  obtain ⟨g0, hg0, hu⟩ := hmemA _ hin.1
  obtain ⟨g1, hg1, hv⟩ := hmemA _ hin.2
  have hg0' := (mem_fixedL N g0).mp hg0
  have hg1' := (mem_fixedL N g1).mp hg1
  have hg01 : g0≠g1 := fun h => huv (by rw [← hu, ← hv, h])
  generalize hℓ : (fullLabels N).getD ei (0,0)=ℓ at hl hcar
  -- carriers of the label: exactly `g0, g1`
  have hcarr : ∀ g, g<nFaces N → (hasEdge (FF N g) ℓ=true ↔ (g=g0 ∨ g=g1)) := by
    intro g hg
    rw [hcar g hg, ← hu, ← hv]
    constructor
    · rintro (h|h)
      · exact Or.inl (hinj g g0 hg hg0'.1 h)
      · exact Or.inr (hinj g g1 hg hg1'.1 h)
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  -- mask value at the edge
  have hlenE : m.edges.length=2697+3*N := by rw [← hN]; exact body_edges_length H x src hx m hmd
  have hM : (glue m.edges.length (posLabel N) e s).getD ei false=
      (match posLabel N ei with | .inl y => bit e y | .inr j => bit s j) := by
    show bit (glue m.edges.length (posLabel N) e s) ei=_
    unfold glue
    rw [bit_ofFn _ ei hei]; rfl
  rw [hM]
  have hℓmem : ℓ∈fullLabels N := by
    rw [← hℓ, getD_eq_getElem' _ _ _ (by rw [fullLabels_length, ← hlenE]; exact hei)]
    exact List.getElem_mem _
  -- facets of the two faces and two-label exclusion
  have hfl : (faceLabels (Con.bodyData H x)).length=nFaces N := by
    obtain ⟨_, hfaces, _, _⟩ := ConvexUnfolding.HullEdgeIncidence.meshFromData_decomposition _ m hmd
    rw [← hlen, hfaces, List.length_map]; exact List.length_map _
  have two : ∀ ℓ', ℓ'≠ℓ → ℓ'.1<ℓ'.2 → hasEdge (FF N g0) ℓ'=true → hasEdge (FF N g1) ℓ'=true → False := by
    intro ℓ' hne hl' h0 h1
    have hfac := fun g hg ℓ'' hl'' => hasEdge_facet H x src hx m hmd g (by rw [hN]; exact hg) ℓ'' hl''
    rw [hN] at hfac
    obtain ⟨a1, a2⟩ := (hfac g0 hg0'.1 ℓ' hl').mp h0
    obtain ⟨b1, b2⟩ := (hfac g1 hg1'.1 ℓ' hl').mp h1
    obtain ⟨c1, c2⟩ := (hfac g0 hg0'.1 ℓ hl).mp ((hcarr g0 hg0'.1).mpr (Or.inl rfl))
    obtain ⟨d1, d2⟩ := (hfac g1 hg1'.1 ℓ hl).mp ((hcarr g1 hg1'.1).mpr (Or.inr rfl))
    exact facet_two_labels _ m hmd _ _ (by rw [hfl]; exact actIdx_lt N g0 hg0'.1)
      (by rw [hfl]; exact actIdx_lt N g1 hg1'.1) (fun h => hg01 (hinj g0 g1 hg0'.1 hg1'.1 h))
      ℓ ℓ' (fun h => hne h.symm) hl hl' c1 c2 a1 a2 d1 d2 b1 b2
  -- `isRetA` from a retained pair with faces `g0, g1`
  have hret : ∀ q, q∈retainedPairs N e → ((q.1=g0 ∧ q.2=g1) ∨ (q.1=g1 ∧ q.2=g0)) →
      isRetA ((retainedPairs N e).map (fun q => (actIdx N q.1, actIdx N q.2))) (edgeAt m ei)=true := by
    intro q hq hqg
    unfold isRetA
    rw [List.any_eq_true]
    refine ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases hqg with ⟨h1, h2⟩|⟨h1, h2⟩
    · left; rw [h1, h2, hu, hv]; exact ⟨rfl, rfl⟩
    · right; rw [h1, h2, hu, hv]; exact ⟨rfl, rfl⟩
  have hq_faces : ∀ q, q∈retainedPairs N e →
      isRetA [(actIdx N q.1, actIdx N q.2)] (edgeAt m ei)=true → ((q.1=g0 ∧ q.2=g1) ∨ (q.1=g1 ∧ q.2=g0)) := by
    intro q hq h
    unfold retainedPairs at hq
    obtain ⟨_, hfix⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hfix
    have hq1 := ((mem_fixedL N q.1).mp hfix.1).1
    have hq2 := ((mem_fixedL N q.2).mp hfix.2).1
    simp only [isRetA, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    rw [← hu, ← hv] at h
    rcases h with ⟨h1, h2⟩|⟨h1, h2⟩
    · exact Or.inl ⟨hinj _ _ hq1 hg0'.1 h1, hinj _ _ hq2 hg1'.1 h2⟩
    · exact Or.inr ⟨hinj _ _ hq1 hg1'.1 h1, hinj _ _ hq2 hg0'.1 h2⟩
  have hisRet : isRetA ((retainedPairs N e).map (fun q => (actIdx N q.1, actIdx N q.2))) (edgeAt m ei)=true →
      ∃ q, q∈retainedPairs N e ∧ ((q.1=g0 ∧ q.2=g1) ∨ (q.1=g1 ∧ q.2=g0)) := by
    intro h
    unfold isRetA at h
    rw [List.any_eq_true] at h
    obtain ⟨r, hr, hrm⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    refine ⟨q, hq, hq_faces q hq ?_⟩
    simp only [isRetA, List.any_cons, List.any_nil, Bool.or_false]
    exact hrm
  have hN1 : 1≤N := by omega
  -- the hinge `(0,1)` is retained
  have hhinge : (0,1)∈retainedPairs N e := by
    unfold retainedPairs
    rw [List.mem_filter]
    refine ⟨List.mem_append_right _ (by rw [hinge20_eq N hN1]; exact List.mem_singleton_self _), ?_⟩
    simp only [Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨(mem_fixedL N 0).mpr ⟨by unfold nFaces; omega, Or.inl rfl⟩,
      (mem_fixedL N 1).mpr ⟨by unfold nFaces; omega, Or.inr (Or.inl rfl)⟩⟩
  have hsrc0 : ∀ g, g<nFaces N → (hasEdge (FF N g) (srcEdge 0)=true ↔ (g=0 ∨ g=1)) := by
    intro g hg
    have := ConvexUnfolding.SectionI.CanB.incid_src N 0 0 (by omega) (by decide) g hg
    rw [patchEnds_explicit N 0 0 (by omega)] at this
    simpa using this
  -- case split on the role of the label
  have hpl : posLabel N ei=(match srcIdx N ℓ with
      | some j => .inr j
      | none => .inl ((extEdges N).idxOf ℓ)) := by
    unfold posLabel; rw [hℓ]; rfl
  rw [hpl]
  cases hsi : srcIdx N ℓ with
  | some j =>
    simp only
    obtain ⟨hj, hjℓ⟩ := (srcIdx_spec N ℓ j).mp hsi
    have hpe : ∀ g, g<nFaces N → (hasEdge (FF N g) ℓ=true ↔
        (g=(patchEnds N (j/3) (j%3)).1 ∨ g=(patchEnds N (j/3) (j%3)).2)) := by
      intro g hg
      have := ConvexUnfolding.SectionI.CanB.incid_src N (j/3) (j%3) (by omega) (Nat.mod_lt _ (by decide)) g hg
      rw [show 3*(j/3)+j%3=j from Nat.div_add_mod j 3, hjℓ] at this
      exact this
    have c0 := (hpe g0 hg0'.1).mp ((hcarr g0 hg0'.1).mpr (Or.inl rfl))
    have c1 := (hpe g1 hg1'.1).mp ((hcarr g1 hg1'.1).mpr (Or.inr rfl))
    obtain ⟨hi0, hk0, hgg⟩ := src_fixed N (j/3) (j%3) g0 g1 (by omega) (by omega) (Nat.mod_lt _ (by decide))
      hg0'.2 hg1'.2 hg01 c0 c1
    have hj0 : j=0 := by omega
    subst hj0
    rw [hs]
    apply hret (0,1) hhinge
    rcases hgg with ⟨h1, h2⟩|⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  | none =>
    simp only
    -- the label is an exterior label
    have hX : ℓ∈extEdges N := by
      rcases List.mem_append.mp ((fullLabels_perm N).mem_iff.mp hℓmem) with h|h
      · exact h
      · unfold srcEdges at h
        obtain ⟨j, hj, hjℓ⟩ := List.mem_map.mp h
        have := (srcIdx_spec N ℓ j).mpr ⟨List.mem_range.mp hj, hjℓ⟩
        rw [hsi] at this; cases this
    have hxl : (extEdges N).idxOf ℓ<2697 := by
      rw [← extEdges_length N]; exact List.idxOf_lt_length_of_mem hX
    have hxg : (extEdges N).getD ((extEdges N).idxOf ℓ) (0,0)=ℓ := by
      rw [getD_eq_getElem' _ _ _ (List.idxOf_lt_length_of_mem hX)]; exact List.getElem_idxOf _
    generalize hy : (extEdges N).idxOf ℓ=y at hxl hxg
    have hext : ∀ g, g<nFaces N → (hasEdge (FF N g) ℓ=true ↔ (g=(extEnds N y).1 ∨ g=(extEnds N y).2)) := by
      intro g hg
      have := ConvexUnfolding.SectionI.CanB.mem_incid_full N ℓ g
      rw [← hxg, ConvexUnfolding.SectionI.CanB.incid_ext_two N y hN1 hxl, hxg] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      constructor
      · intro h; exact this.mpr ⟨hg, h⟩
      · intro h; exact (this.mp h).2
    have hE1 : (extEnds N y).1<nFaces N ∧ hasEdge (FF N (extEnds N y).1) ℓ=true := by
      have := ConvexUnfolding.SectionI.CanB.mem_incid_full N ℓ (extEnds N y).1
      rw [← hxg, ConvexUnfolding.SectionI.CanB.incid_ext_two N y hN1 hxl, hxg] at this
      exact this.mp (by simp)
    have hE2 : (extEnds N y).2<nFaces N ∧ hasEdge (FF N (extEnds N y).2) ℓ=true := by
      have := ConvexUnfolding.SectionI.CanB.mem_incid_full N ℓ (extEnds N y).2
      rw [← hxg, ConvexUnfolding.SectionI.CanB.incid_ext_two N y hN1 hxl, hxg] at this
      exact this.mp (by simp)
    have e1 := (hcarr _ hE1.1).mp hE1.2
    have e2 := (hcarr _ hE2.1).mp hE2.2
    have f0 := (hext g0 hg0'.1).mp ((hcarr g0 hg0'.1).mpr (Or.inl rfl))
    have f1 := (hext g1 hg1'.1).mp ((hcarr g1 hg1'.1).mpr (Or.inr rfl))
    cases hb : bit e y with
    | true =>
      apply hret (extEnds N y)
      · unfold retainedPairs
        rw [List.mem_filter]
        refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨y, List.mem_filter.mpr
          ⟨List.mem_range.mpr hxl, hb⟩, rfl⟩), ?_⟩
        simp only [Bool.and_eq_true, List.contains_iff_mem]
        refine ⟨?_, ?_⟩
        · rcases e1 with h|h <;> rw [h] <;> assumption
        · rcases e2 with h|h <;> rw [h] <;> assumption
      · omega
    | false =>
      cases hr : isRetA ((retainedPairs N e).map (fun q => (actIdx N q.1, actIdx N q.2))) (edgeAt m ei) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨q, hq, hqg⟩ := hisRet hr
        unfold retainedPairs at hq
        obtain ⟨hq, _⟩ := List.mem_filter.mp hq
        rcases List.mem_append.mp hq with h|h
        · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp h
          obtain ⟨hy'l, hby'⟩ := List.mem_filter.mp hy'
          have hy'l' := List.mem_range.mp hy'l
          have hl' : ((extEdges N).getD y' (0,0)).1<((extEdges N).getD y' (0,0)).2 :=
            ConvexUnfolding.SectionI.CanB.extEdges_lt N _
              (by rw [getD_eq_getElem' _ _ _ (by rw [extEdges_length]; exact hy'l')]; exact List.getElem_mem _)
          have hext' : ∀ g, g=(extEnds N y').1 ∨ g=(extEnds N y').2 →
              hasEdge (FF N g) ((extEdges N).getD y' (0,0))=true := by
            intro g hg
            have := ConvexUnfolding.SectionI.CanB.mem_incid_full N ((extEdges N).getD y' (0,0)) g
            rw [ConvexUnfolding.SectionI.CanB.incid_ext_two N y' hN1 hy'l'] at this
            exact (this.mp (by rcases hg with rfl|rfl <;> simp)).2
          by_cases hyy : y'=y
          · subst hyy; rw [hb] at hby'; cases hby'
          · apply two ((extEdges N).getD y' (0,0)) ?_ hl'
            · apply hext'; omega
            · apply hext'; omega
            intro heq
            apply hyy
            rw [← hxg] at heq
            exact (List.Nodup.getD_inj (by rw [extEdges_length]; exact hy'l')
              (by rw [extEdges_length]; exact hxl) (extEdges_nodup N)).mp heq
        · rw [List.mem_singleton.mp h, hinge20_eq N hN1] at hqg
          have hne : srcEdge 0≠ℓ := by
            intro heq
            have := (srcIdx_spec N ℓ 0).mpr ⟨by omega, heq⟩
            rw [hsi] at this; cases this
          apply two (srcEdge 0) hne (ConvexUnfolding.SectionI.CanB.srcEdge_lt 0)
          · apply (hsrc0 g0 hg0'.1).mpr; simp only at hqg; omega
          · apply (hsrc0 g1 hg1'.1).mpr; simp only at hqg; omega

/-- **`AsmMatchSpec` for the constructed body**, from Theorem V's specification. -/
theorem asmMatch_body (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) :
    NGForward.AsmMatchSpec (fun x => meshOf (Con.bodyData H x)) := by
  intro x src hx e σ β _ hσ _ hβ _ l hl d hd
  obtain ⟨_, hs, _⟩ := hV x src hx
  obtain ⟨m, hmd⟩ := Option.isSome_iff_exists.mp hs
  have hmo : meshOf (Con.bodyData H x)=m := by unfold meshOf; rw [hmd]; rfl
  simp only [hmo]
  obtain ⟨part, hpart, rfl⟩ := asmData_mem _ e l hl d hd
  obtain ⟨hlen, hinj, _, _⟩ := body_faces H x src hx m hmd
  have hpnd : part.Nodup := hpart.nodup (fixedL_nodup _)
  have hpb : ∀ g, g∈part → g<nFaces (srcN x) := fun g hg => ((mem_fixedL _ g).mp (hpart.subset hg)).1
  refine ⟨?_, ?_, ?_⟩
  · show ((part.map (actIdx (srcN x))).mergeSort _).Nodup
    apply (List.mergeSort_perm _ _).nodup_iff.mpr
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp hpnd).imp_of_mem
      (fun ha hb hne heq => hne (hinj _ _ (hpb _ ha) (hpb _ hb) heq))
  · intro a ha
    unfold viewFaces at ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp ha)
    rw [hlen]; exact actIdx_lt _ g (hpb g hg)
  · have hT : 1≤(BinarySource.compileSource src).triples := by
      have := ExteriorCount.nSrc_pos x src hx; unfold ExteriorCount.nSrc at this; omega
    obtain ⟨b, r, hrec⟩ := recover_ne_nil σ (by rw [hσ]; omega)
    obtain ⟨b', r', hβ'⟩ := List.exists_cons_of_length_pos (l:=β) (by rw [hβ]; omega)
    have hs0 : bit (srcWord (ConvexUnfolding.CountingSimplePadding.recover σ) β) 0=true := by
      rw [hrec, hβ']; exact srcWord_bit0 _ _ _ _
    have hv := viewMatches_body H x src hx m hmd e _ hs0 part hpart
    show ViewMatches m (glue (meshOf (Con.bodyData H x)).edges.length (layoutOf x).posLabel e
      (srcWord (ConvexUnfolding.CountingSimplePadding.recover σ) β)) (viewFaces (srcN x) part) _
    rw [hmo]
    have hpl : (layoutOf x).posLabel=posLabel (srcN x) := rfl
    rw [hpl]
    dsimp only
    exact hv

/-- **`NGForwardSpec` for the body** from the weak U(a) and Theorem V's specification. -/
theorem ngForward_body (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x1 : W → W → Bool)
    (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hParse : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.parseMesh (bodyW x)=some (meshOf (Con.bodyData H x)))
    (hUaF : ConvexUnfolding.SectionI.Fib.UaForwardSpec (fun x => meshOf (Con.bodyData H x))
      (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW)) :
    Hyp.NGForwardSpec (fun x => meshOf (Con.bodyData H x)) bodyW :=
  NGForward.ngForward_of_matches _ x1 x1W asmW bodyW h1 hasm hParse hUaF
    (fun x src hp => BodyCorners.body_cornersDistinct H hV x src hp) (asmMatch_body H hV)

end ConvexUnfolding.SectionI.Strong.AsmMatch
