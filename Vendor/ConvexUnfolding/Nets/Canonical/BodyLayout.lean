module

public import ConvexUnfolding.Nets.Canonical.CheckSpec
public import ConvexUnfolding.Input.HullEdgeIncidence
public import ConvexUnfolding.Input.TriangleEdges
public import ConvexUnfolding.Input.BinaryHullSupport
public import ConvexUnfolding.Nets.Fibers.SourcePatchLabels
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The body's labelled mesh realises the layout (face/edge correspondence)

The hypothesis `RealisesLayout` of `ConvexUnfolding.Nets.Canonical.CheckSpec` is reduced here to a statement about the
body *data* only: the facet labels of the target record are the faces of the mesh
`ExteriorMesh.fullFaces N`, up to a renumbering of faces (`FacesRealise`, below; the corner sets
agree, the order is free). The edges, their sorted order and their incidences are then *derived*
from the unchanged `meshFromData` (`edgeLabels`, `incident`, `makeEdge`).

Proved here (only the displayed hypotheses):

* `fullLabels_mem` — the members of `fullLabels N` are exactly the (increasing) edges of the faces
  of `fullFaces N`;
* `incid_src` — the faces of `fullFaces N` carrying the source label `3i+k` are exactly the two
  faces `patchEnds N i k`;
* `incid_ext_two` — every exterior label lies on exactly two faces of `fullFaces N` (`N ≥ 1`);
* `edgeLabels_eq` — under `FacesRealise`, `edgeLabels (faceLabels d) = fullLabels N` when
  `meshFromData d` succeeds;
* `realises_of_faces` — `meshFromData d = some msh` and `FacesRealise (faceLabels d) N`
  (`N ≥ 1`) give `RealisesLayout msh N (ExteriorCount.layout N)`;
* `check_spec_faces` — **`Interface.CheckSpec (meshOf ∘ bodyData) (geoData bodyData)` from
  `TheoremVSpec bodyData` and `FacesRealise (faceLabels (bodyData x)) (srcN x)` on valid words.**

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData

/-! ### 1. Faces of the mesh -/

/-- Face `g` of the mesh with `N` sources. -/
abbrev FF (N g : Nat) : Tri := (fullFaces N).getD g (0,0,0)

theorem fullFaces_length (N : Nat) : (fullFaces N).length=2*N+1798 := by
  simp [fullFaces, srcFaces_length, extFaces, lengths_ok.2.2.1]

theorem getD_append_left' {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (h : i<l1.length) :
    (l1++l2).getD i d=l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (h : l1.length≤i) :
    (l1++l2).getD i d=l2.getD (i-l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem FF_src (N g : Nat) (hg : g≤2*N) : FF N g=gen 2 285 N g := by
  unfold FF fullFaces
  rw [getD_append_left' _ _ _ _ (by rw [srcFaces_length]; omega), srcFaces_getD N g hg]

theorem FF_ext (N g : Nat) (hg : 2*N+1≤g) (hg' : g<2*N+1798) :
    FF N g=SectionC.HistoryPlan.mapLabels (sh N) (F0 (g-(2*N+1))) := by
  unfold FF fullFaces
  rw [getD_append_right' _ _ _ _ (by rw [srcFaces_length]; omega), srcFaces_length]
  unfold extFaces F0
  have hl := lengths_ok.2.2.1
  rw [getD_lt _ (by simp; omega), getD_lt _ (by omega), List.getElem_map]

/-- For an increasing pair, `hasEdge` means: both ends are corners. -/
theorem hasEdge_iff_corners (t : Tri) (e : Nat × Nat) (he : e.1<e.2) :
    hasEdge t e=true ↔ Corner e.1 t ∧ Corner e.2 t := by
  rcases t with ⟨x,y,z⟩
  rcases e with ⟨a,b⟩
  unfold hasEdge edgeOf Corner
  simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at he ⊢
  constructor
  · rintro ((⟨h1,h2⟩|⟨h1,h2⟩)|⟨h1,h2⟩) <;> omega
  · rintro ⟨h1,h2⟩; omega

/-- A shifted (exterior) face has no source corner. -/
theorem ext_no_source (N q v : Nat) (hv : 285≤v ∧ v<285+N) :
    ¬Corner v (SectionC.HistoryPlan.mapLabels (sh N) (F0 q)) := by
  unfold Corner SectionC.HistoryPlan.mapLabels
  simp only [sh, SectionC.FixedGuardConstruction.sourceShift]
  repeat' split
  all_goals omega

theorem gen_explicit (N f : Nat) (hN : 1≤N) (hf : f≤2*N) :
    gen 2 285 N f=(0,1,284+N) ∨ (f=0 ∧ gen 2 285 N f=(2,0,285)) ∨
    (2≤f ∧ f<2*N ∧ f%2=0 ∧ gen 2 285 N f=(284+f/2,0,285+f/2)) ∨
    (f=1 ∧ gen 2 285 N f=(1,2,285)) ∨
    (3≤f ∧ f<2*N ∧ f%2=1 ∧ gen 2 285 N f=(1,284+f/2,285+f/2)) := by
  by_cases h1 : f=2*N
  · left; rw [gen, ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false (show ¬N=0 by omega))]
    simp only [Prod.mk.injEq, true_and] <;> (try and_intros) <;> omega
  by_cases h2 : f%2=0
  · by_cases h3 : f/2=0
    · right; left; refine ⟨by omega, ?_⟩
      rw [gen, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h3)]
      simp only [Prod.mk.injEq, true_and] <;> (try and_intros) <;> omega
    · right; right; left; refine ⟨by omega, by omega, h2, ?_⟩
      rw [gen, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h3)]
      simp only [Prod.mk.injEq, and_true] <;> (try and_intros) <;> omega
  · by_cases h3 : f/2=0
    · right; right; right; left; refine ⟨by omega, ?_⟩
      rw [gen, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_left_of_eq_true _ _ (eq_true h3)]
      simp only [Prod.mk.injEq, true_and] <;> (try and_intros) <;> omega
    · right; right; right; right; refine ⟨by omega, by omega, by omega, ?_⟩
      rw [gen, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3)]
      simp only [Prod.mk.injEq, true_and, and_true] <;> (try and_intros) <;> omega

/-- **Converse source incidence.** An edge of a source face with a source endpoint is a
source-internal label. -/
theorem src_edge_converse (N f : Nat) (hf : f≤2*N) (e : Nat × Nat)
    (h : hasEdge (gen 2 285 N f) e=true) (hs : 285≤e.2 ∧ e.2<285+N) :
    ∃j, j<3*N ∧ srcEdge j=e := by
  rcases e with ⟨a,b⟩
  obtain ⟨d1,d2,d3⟩ := gen_distinct N f hf
  obtain ⟨hlt,ha,hb⟩ := hasEdge_corner _ (a,b) h d1 d2 d3
  simp only at hlt ha hb hs
  by_cases h0 : a=0
  · subst h0
    refine ⟨3*(b-285)+1, by omega, ?_⟩
    rw [srcEdge_explicit, iteF (by omega), iteT (by omega)]
    simp only [Prod.mk.injEq, true_and]; omega
  by_cases h1 : a=1
  · subst h1
    refine ⟨3*(b-285)+2, by omega, ?_⟩
    rw [srcEdge_explicit, iteF (by omega), iteF (by omega)]
    simp only [Prod.mk.injEq, true_and]; omega
  refine ⟨3*(b-285), by omega, ?_⟩
  rw [srcEdge_explicit, iteT (by omega), show 3*(b-285)/3=b-285 by omega]
  simp only [Prod.mk.injEq]
  refine ⟨?_, by omega⟩
  rcases gen_explicit N f (by omega) hf with hg|⟨_,hg⟩|⟨_,_,_,hg⟩|⟨_,hg⟩|⟨_,_,_,hg⟩ <;>
    rw [hg] at ha hb <;> simp only [Corner] at ha hb <;> (split <;> omega)

theorem srcEdge_lt (j : Nat) : (srcEdge j).1<(srcEdge j).2 := by
  rw [srcEdge_explicit]; repeat' split
  all_goals simp only; omega

theorem srcEdge_snd (j : Nat) : (srcEdge j).2=285+j/3 := by
  rw [srcEdge_explicit]; repeat' split
  all_goals rfl

theorem extLit_strict : extEdgesLit.all (fun e => decide (e.1<e.2))=true := by decide +kernel

theorem extEdges_lt (N : Nat) (e : Nat × Nat) (he : e∈extEdges N) : e.1<e.2 := by
  unfold extEdges at he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  have := List.all_eq_true.mp extLit_strict d hd
  simp only [decide_eq_true_eq] at this
  unfold shiftPair
  exact Nat.lt_of_le_of_ne (sh_mono.mpr (Nat.le_of_lt this)) (fun h => by
    have := sh_eq.mp h; omega)

/-- `srcEdge (3i+k)` is the pair of `act`-images of `primEnds i k`. -/
theorem srcEdge_ik (i k : Nat) (hk : k<3) :
    srcEdge (3*i+k)=(act (ConvexUnfolding.SectionG.SourcePatchCuts.primEnds i k).1, act (ConvexUnfolding.SectionG.SourcePatchCuts.primEnds i k).2) := by
  unfold srcEdge
  rw [show (3*i+k)/3=i by omega, show (3*i+k)%3=k by omega]

/-- **The faces carrying a source label.** -/
theorem incid_src (N i k : Nat) (hi : i<N) (hk : k<3) (g : Nat) (hg : g<2*N+1798) :
    hasEdge (FF N g) (srcEdge (3*i+k))=true ↔ g=(patchEnds N i k).1 ∨ g=(patchEnds N i k).2 := by
  rw [hasEdge_iff_corners _ _ (srcEdge_lt _)]
  obtain ⟨_,hp1,hp2,hinc⟩ := label_incidence N i k hi hk
  by_cases hgs : g≤2*N
  · rw [FF_src N g hgs, srcEdge_ik i k hk]
    exact hinc g hgs
  · rw [FF_ext N g (by omega) hg]
    constructor
    · rintro ⟨_,h2⟩
      exact absurd h2 (ext_no_source N _ _ (by rw [srcEdge_snd]; omega))
    · rintro (rfl|rfl) <;> omega

/-- The exterior labels lie on exactly two faces of the full mesh. -/
theorem incid_ext_two (N x : Nat) (hN : 1≤N) (hx : x<2697) :
    incid (fullFaces N) ((extEdges N).getD x (0,0))=
      [(extEnds N x).1,(extEnds N x).2] := by
  by_cases hp : isPortB (E0 x)=true
  · obtain ⟨c,hc,hce⟩ : ∃ c, c<3 ∧ E0 x=portEdge c := by
      rcases (isPortB_iff _).mp hp with h|h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,h⟩
    have hge : (extEdges N).getD x (0,0)=portEdge c := by
      rw [extEdges_getD N x hx, hce, portEdge_shift]
    unfold extEnds
    rw [hge, incid_full_port N c hN hc]
    rfl
  · have hp' : isPortB (E0 x)=false := by simpa using hp
    unfold extEnds
    rw [incid_full_nonport N x hx hp']
    rfl

theorem portEdge_mem (N c : Nat) (hc : c<3) : portEdge c∈extEdges N := by
  obtain ⟨he0,hlt0⟩ := E0_port c hc
  have h := extEdges_getD N _ hlt0
  rw [he0, portEdge_shift] at h
  rw [← h, getD_lt _ (by rw [extEdges_length]; exact hlt0)]
  exact List.getElem_mem _

theorem mem_incid_full (N : Nat) (e : Nat × Nat) (g : Nat) :
    g∈incid (fullFaces N) e ↔ g<2*N+1798 ∧ hasEdge (FF N g) e=true := by
  unfold incid
  rw [mem_incidFrom, fullFaces_length]
  simp

/-- **Members of the sorted label list**: the increasing edges of the faces of the full mesh. -/
theorem fullLabels_mem (N : Nat) (_hN : 1≤N) (e : Nat × Nat) :
    e∈fullLabels N ↔ e.1<e.2 ∧ ∃g, g<2*N+1798 ∧ hasEdge (FF N g) e=true := by
  rw [(fullLabels_perm N).mem_iff, List.mem_append]
  constructor
  · rintro (h|h)
    · refine ⟨extEdges_lt N e h, ?_⟩
      obtain ⟨f,hf,he⟩ := ((extEdges_spec N).2 e).mp h
      obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp hf
      have hl := lengths_ok.2.2.1
      have hq' : q<1797 := by simpa [extFaces, hl] using hq
      refine ⟨2*N+1+q, by omega, ?_⟩
      rw [FF_ext N _ (by omega) (by omega), show 2*N+1+q-(2*N+1)=q by omega]
      unfold extFaces F0 at *
      rw [getD_lt _ (by omega)]
      simpa [List.getElem_map] using he
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have hj' := List.mem_range.mp hj
      refine ⟨srcEdge_lt j, ?_⟩
      obtain ⟨i,k,hk,rfl⟩ : ∃ i k, k<3 ∧ j=3*i+k := ⟨j/3, j%3, by omega, by omega⟩
      have hb := (label_incidence N i k (by omega) hk).2.1
      refine ⟨(patchEnds N i k).1, by omega, ?_⟩
      exact (incid_src N i k (by omega) hk _ (by omega)).mpr (Or.inl rfl)
  · rintro ⟨hlt,g,hg,he⟩
    by_cases hgs : g≤2*N
    · rw [FF_src N g hgs] at he
      rcases src_edge_shape N g hgs e he with hp|hs
      · left
        rcases (isPortB_iff _).mp hp with h|h|h <;> rw [h]
        · exact portEdge_mem N 0 (by decide)
        · exact portEdge_mem N 1 (by decide)
        · exact portEdge_mem N 2 (by decide)
      · right
        obtain ⟨j,hj,rfl⟩ := src_edge_converse N g hgs e he hs
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    · left
      rw [FF_ext N g (by omega) hg] at he
      refine ((extEdges_spec N).2 e).mpr ⟨_, ?_, he⟩
      unfold extFaces F0
      have hl := lengths_ok.2.2.1
      rw [getD_lt _ (by omega)]
      exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩

/-! ### 2. Body faces realising the full mesh -/

/-- The facet labels `fs` of a target record are the faces of `fullFaces N` up to a renumbering
`σ` of the faces (inverse `τ`): same number of faces, and facet `f` has the same corner set as
face `σ f` of the full mesh. -/
def FacesRealise (fs : List BinaryTarget.FacetLabel) (N : Nat) : Prop :=
  fs.length=2*N+1798 ∧ ∃σ τ : Nat → Nat,
    (∀f, f<2*N+1798 → σ f<2*N+1798 ∧ τ (σ f)=f) ∧
    (∀g, g<2*N+1798 → τ g<2*N+1798 ∧ σ (τ g)=g) ∧
    (∀f v, f<2*N+1798 → (BinaryTarget.containsVertex (fs.getD f ⟨0,0,0⟩) v=true ↔ Corner v (FF N (σ f))))

/-- Increasing pairs of a strictly increasing facet are its three edges. -/
theorem facet_pair_iff (f : BinaryTarget.FacetLabel) (hab : f.a<f.b) (hbc : f.b<f.c) (e : Nat × Nat) :
    (e=(f.a,f.b) ∨ e=(f.a,f.c) ∨ e=(f.b,f.c)) ↔
      e.1<e.2 ∧ BinaryTarget.containsVertex f e.1=true ∧ BinaryTarget.containsVertex f e.2=true := by
  rcases f with ⟨a,b,c⟩
  rcases e with ⟨x,y⟩
  simp only [BinaryTarget.containsVertex, decide_eq_true_eq, Prod.mk.injEq] at hab hbc ⊢
  omega

theorem lexLt_of_le_ne (a b : Nat × Nat) (h : a.1<b.1 ∨ (a.1=b.1 ∧ a.2≤b.2)) (hne : a≠b) :
    lexLt a b=true := by
  rcases a with ⟨a1,a2⟩; rcases b with ⟨b1,b2⟩
  unfold lexLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, ne_eq,
    Prod.mk.injEq] at h hne ⊢
  omega

/-- **The sorted edge list of the body is the label list.** -/
theorem edgeLabels_eq (d : BinaryTarget.Data) (msh : MaskAdapter.Mesh)
    (hm : BinaryTarget.meshFromData d=some msh) (N : Nat) (hN : 1≤N)
    (hF : FacesRealise (BinaryTarget.faceLabels d) N) :
    BinaryTarget.edgeLabels (BinaryTarget.faceLabels d)=fullLabels N := by
  obtain ⟨hhull,_,_,_⟩ := HullEdgeIncidence.meshFromData_decomposition d msh hm
  obtain ⟨hlen,σ,τ,hσ,hτ,hc⟩ := hF
  generalize hfs : BinaryTarget.faceLabels d=fs at hhull hlen hc ⊢
  have hstrict : ∀ f, f∈fs → f.a<f.b ∧ f.b<f.c := by
    intro f hf
    have := (BinaryTarget.mem_candidates _ f).mp ((BinaryTarget.hullFacets_membership _ fs hhull f).mp hf).1
    exact ⟨this.1, this.2.1⟩
  apply sorted_unique
  · have hs := HullEdgeIncidence.edgeLabels_sorted fs
    have hn := List.nodup_iff_pairwise_ne.mp (HullEdgeIncidence.edgeLabels_nodup fs)
    exact (hs.and hn).imp (fun ⟨h1,h2⟩ => lexLt_of_le_ne _ _ h1 h2)
  · exact fullLabels_sorted N
  · intro e
    rw [TriangleEdges.mem_edgeLabels_iff, fullLabels_mem N hN]
    constructor
    · rintro ⟨f,hf,hp⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hf
      have hil : i<2*N+1798 := by omega
      have hst := hstrict _ hf
      obtain ⟨hlt,h1,h2⟩ := (facet_pair_iff _ hst.1 hst.2 e).mp hp
      have hgi : fs.getD i ⟨0,0,0⟩=fs[i] := getD_lt _ hi
      rw [← hgi, hc i _ hil] at h1 h2
      exact ⟨hlt, σ i, (hσ i hil).1, (hasEdge_iff_corners _ _ hlt).mpr ⟨h1,h2⟩⟩
    · rintro ⟨hlt,g,hg,he⟩
      obtain ⟨h1,h2⟩ := (hasEdge_iff_corners _ _ hlt).mp he
      obtain ⟨hτg,hστ⟩ := hτ g hg
      rw [← hστ, ← hc _ _ hτg] at h1 h2
      have hi : τ g<fs.length := by omega
      have hgi : fs.getD (τ g) ⟨0,0,0⟩=fs[τ g] := getD_lt _ hi
      rw [hgi] at h1 h2
      have hst := hstrict _ (List.getElem_mem hi)
      exact ⟨_, List.getElem_mem hi, (facet_pair_iff _ hst.1 hst.2 e).mpr ⟨hlt,h1,h2⟩⟩

/-- Two distinct incident faces of a label carried by exactly the two faces `u, v`. -/
theorem joins_of_incident {u v a b : Nat} {σ τ : Nat → Nat} (n : Nat)
    (hσ : ∀f, f<n → σ f<n ∧ τ (σ f)=f) (ha : a<n) (hb : b<n) (hab : a≠b)
    (hma : σ a=u ∨ σ a=v) (hmb : σ b=u ∨ σ b=v) : Joins (u,v) (σ a) (σ b) := by
  have hne : σ a≠σ b := fun h => hab (by rw [← (hσ a ha).2, ← (hσ b hb).2, h])
  unfold Joins
  simp only
  rcases hma with h1|h1 <;> rcases hmb with h2|h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact absurd (h1.trans h2.symm) hne

/-- **Realisation from the face correspondence.** -/
theorem realises_of_faces (d : BinaryTarget.Data) (msh : MaskAdapter.Mesh)
    (hm : BinaryTarget.meshFromData d=some msh) (N : Nat) (hN : 1≤N)
    (hF : FacesRealise (BinaryTarget.faceLabels d) N) :
    RealisesLayout msh N (ExteriorCount.layout N) := by
  have hEL := edgeLabels_eq d msh hm N hN hF
  obtain ⟨_,hfaces,hedges,hval⟩ := HullEdgeIncidence.meshFromData_decomposition d msh hm
  obtain ⟨hlen,σ,τ,hσ,hτ,hc⟩ := hF
  have hFl : msh.faces.length=2*N+1798 := by
    rw [hfaces, List.length_map, ← hlen]; simp [BinaryTarget.faceLabels]
  generalize hfs : BinaryTarget.faceLabels d=fs at hEL hedges hlen hc
  have hEl : msh.edges.length=2697+3*N := by
    rw [BinaryTarget.mapPartial_length _ _ _ hedges, hEL, fullLabels_length]
  -- the edge at sorted position `p` and its two faces
  have hedge : ∀ p, p<2697+3*N →
      BinaryTarget.incident fs ((fullLabels N).getD p (0,0))=
        [(MaskAdapter.edgeAt msh p).face0,(MaskAdapter.edgeAt msh p).face1] := by
    intro p hp
    have h := HullEdgeIncidence.mapPartial_index _ _ _ (0,0) MaskAdapter.defaultEdge hedges p
      (by rw [hEL, fullLabels_length]; exact hp)
    rw [hEL] at h
    exact (HullEdgeIncidence.makeEdge_exact fs _ _ h).1
  -- every face of the edge at position `p` carries its label, after renumbering
  have hface : ∀ p, p<2697+3*N → ((fullLabels N).getD p (0,0)).1<((fullLabels N).getD p (0,0)).2 →
      ∀ a, (a=(MaskAdapter.edgeAt msh p).face0 ∨ a=(MaskAdapter.edgeAt msh p).face1) →
        a<2*N+1798 ∧ hasEdge (FF N (σ a)) ((fullLabels N).getD p (0,0))=true := by
    intro p hp hlt a ha
    have hm : a∈BinaryTarget.incident fs ((fullLabels N).getD p (0,0)) := by
      rw [hedge p hp]; rcases ha with rfl|rfl <;> simp
    obtain ⟨hal,h1,h2⟩ := (HullEdgeIncidence.mem_incident_iff _ _ _).mp hm
    have hal' : a<2*N+1798 := by omega
    rw [hc a _ hal'] at h1 h2
    exact ⟨hal', (hasEdge_iff_corners _ _ hlt).mpr ⟨h1,h2⟩⟩
  have hne : ∀ p, p<2697+3*N → (MaskAdapter.edgeAt msh p).face0≠(MaskAdapter.edgeAt msh p).face1 :=
    fun p hp => (hval.2.2 p (by omega)).2.2.1
  have hL := label_partition N
  refine ⟨by rw [hFl]; simp [ExteriorCount.layout], by rw [hEl]; simp [ExteriorCount.layout],
    σ, τ, by rw [hFl]; exact hσ, by rw [hFl]; exact hτ, ?_, ?_⟩
  · intro x hx
    have hx' : x<2697 := by simpa [ExteriorCount.layout] using hx
    show Joins ((extEnds N x).1,(extEnds N x).2) _ _
    have hp := (hL.1 x hx').1
    have hmem : (extEdges N).getD x (0,0)∈fullLabels N :=
      (fullLabels_perm N).mem_iff.mpr (List.mem_append_left _
        (by rw [getD_lt _ (by rw [extEdges_length]; exact hx')]; exact List.getElem_mem _))
    have hℓ : (fullLabels N).getD (extPos N x) (0,0)=(extEdges N).getD x (0,0) := by
      unfold extPos
      rw [getD_lt _ (List.idxOf_lt_length_of_mem hmem)]
      exact List.getElem_idxOf _
    have hlt : ((fullLabels N).getD (extPos N x) (0,0)).1<((fullLabels N).getD (extPos N x) (0,0)).2 := by
      rw [hℓ]; exact extEdges_lt N _ (by rw [getD_lt _ (by rw [extEdges_length]; exact hx')]; exact List.getElem_mem _)
    have hmem2 : ∀ a, (a=(MaskAdapter.edgeAt msh (extPos N x)).face0 ∨
        a=(MaskAdapter.edgeAt msh (extPos N x)).face1) → σ a=(extEnds N x).1 ∨ σ a=(extEnds N x).2 := by
      intro a ha
      obtain ⟨hal,he⟩ := hface _ hp hlt a ha
      rw [hℓ] at he
      have := (mem_incid_full N _ (σ a)).mpr ⟨(hσ a hal).1, he⟩
      rw [incid_ext_two N x hN hx'] at this
      simpa using this
    exact joins_of_incident (2*N+1798) hσ (hface _ hp hlt _ (Or.inl rfl)).1
      (hface _ hp hlt _ (Or.inr rfl)).1 (hne _ hp) (hmem2 _ (Or.inl rfl)) (hmem2 _ (Or.inr rfl))
  · intro i k hi hk
    show Joins ((patchEnds N i k).1,(patchEnds N i k).2) _ _
    have hj : 3*i+k<3*N := by omega
    have hp := (hL.2.1 _ hj).1
    have hmem : srcEdge (3*i+k)∈fullLabels N :=
      (fullLabels_perm N).mem_iff.mpr (List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_range.mpr hj, rfl⟩))
    have hℓ : (fullLabels N).getD (srcPos N (3*i+k)) (0,0)=srcEdge (3*i+k) := by
      unfold srcPos
      rw [getD_lt _ (List.idxOf_lt_length_of_mem hmem)]
      exact List.getElem_idxOf _
    have hlt : ((fullLabels N).getD (srcPos N (3*i+k)) (0,0)).1<
        ((fullLabels N).getD (srcPos N (3*i+k)) (0,0)).2 := by
      rw [hℓ]; exact srcEdge_lt _
    have hmem2 : ∀ a, (a=(MaskAdapter.edgeAt msh (srcPos N (3*i+k))).face0 ∨
        a=(MaskAdapter.edgeAt msh (srcPos N (3*i+k))).face1) →
        σ a=(patchEnds N i k).1 ∨ σ a=(patchEnds N i k).2 := by
      intro a ha
      obtain ⟨hal,he⟩ := hface _ hp hlt a ha
      rw [hℓ] at he
      exact (incid_src N i k hi hk _ (hσ a hal).1).mp he
    exact joins_of_incident (2*N+1798) hσ (hface _ hp hlt _ (Or.inl rfl)).1
      (hface _ hp hlt _ (Or.inr rfl)).1 (hne _ hp) (hmem2 _ (Or.inl rfl)) (hmem2 _ (Or.inr rfl))

/-! ### 3. `hCheck` from the face correspondence -/

/-- **`hCheck` for the body mesh from Theorem V and the face correspondence.** -/
theorem check_spec_faces (bodyData : W → BinaryTarget.Data) (hV : TheoremVSpec bodyData)
    (hF : ∀x src, BinarySource.parse x=some src →
      FacesRealise (BinaryTarget.faceLabels (bodyData x)) (srcN x)) :
    CheckSpec (fun x => meshOf (bodyData x)) (geoData bodyData) := by
  refine check_spec_body bodyData hV ?_
  intro x src hp
  have hs := (hV x src hp).2.1
  have hN : 1≤srcN x := by rw [srcN_of_parse hp]; exact ExteriorCount.nSrc_pos x src hp
  cases hmd : BinaryTarget.meshFromData (bodyData x) with
  | none => rw [hmd] at hs; simp at hs
  | some msh =>
    have e : meshOf (bodyData x)=msh := by simp [meshOf, hmd]
    rw [e]
    exact realises_of_faces _ msh hmd _ hN (hF x src hp)

end ConvexUnfolding.SectionI.CanB
