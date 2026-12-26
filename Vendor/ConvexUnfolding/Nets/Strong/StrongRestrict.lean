module

public import ConvexUnfolding.Nets.Strong.SubtreeGlue
public import ConvexUnfolding.Nets.Strong.StrongExterior

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Strong acceptance restricts to assemblies (prose Lemma 3.2 "only if", view level)

Module `ConvexUnfolding.Nets.Strong.StrongRestrict`,
namespace `ConvexUnfolding.SectionI.Strong.Restrict`.

The design notes Lemma 3.2 ("only if"): if the full mask `m = F(α,β,e)` is strongly accepted,
then every assembly `X` of `e` passes NG, because the development of `X` is the restriction of
`Dev(m)` and (Lemma 1.12) gluing inside `X` is gluing in `m`. This module proves the view-level
statement in Lean for EXT's view meshes `viewMeshA m A R` (the mesh test `X2⁺` checks).

Proved (over `ℚ`; no polytope assumption beyond `CornersDistinct`):

* `inHull_permute`, `closed_permute`, `contact_permute`: the glued-part and closed-contact
  predicates are invariant under reordering corners (the mask reordered with them);
* **`contact_of_strong`**: a strongly accepted mesh satisfies closed contact only in the
  union-find glued part, *in the original numbering*, for **every** development `q` with the
  retained hinges glued, the physical metrics and disjoint interiors;
* **`strong_of_contact`**: conversely, weak acceptance plus one such development with the
  original-numbering contact property gives strong acceptance;
* `view_edge`, `view_edge_of`, `view_identified`, `glue_view`: EXT's view mesh and its mask in
  terms of the full mesh (edge correspondence; identification through the edges inside `A`;
  Lemma 1.12 transferred to the view numbering);
* **`ngView_of_strong`**: if the full mesh is strongly accepted under `M`, the view
  `viewMeshA m A R` is weakly accepted, `A` is duplicate-free and inside the mesh, the faces have
  distinct corner points, the view's retained edges are exactly the `M`-retained edges inside `A`
  (`ViewMatches`), and `A` is connected through `M`-retained edges inside `A`
  (`SubtreeConnected`), then `Exterior.ngView m A R = true`;
* `strong_view_of_strong`: under the same hypotheses, `StrongTarget.check` of the view.

With them, `NGForwardSpec` follows.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.Restrict

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker
open ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.Strong.LemmaP (CornersDistinct)
open ConvexUnfolding.SectionI.Strong.SubtreeGlue
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA edgeInA isRetA reindex)

/-! ### Corner reordering -/

theorem inHull_iff3 (a b c : Point Rat) (g : Fin 3 → Bool) (x : Point Rat) :
    InHull (⟨a, b, c⟩ : Triangle Rat) g x ↔ ∃ α β γ : Rat, 0≤α ∧ 0≤β ∧ 0≤γ ∧ α+β+γ=1 ∧
      x=(α*a.1+β*b.1+γ*c.1, α*a.2+β*b.2+γ*c.2) ∧
      (g 0=false → α=0) ∧ (g 1=false → β=0) ∧ (g 2=false → γ=0) := by
  constructor
  · rintro ⟨α, β, γ, h1, h2, h3, h4, h5, h6⟩
    exact ⟨α, β, γ, h1, h2, h3, h4, h5, h6 0, h6 1, h6 2⟩
  · rintro ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
    refine ⟨α, β, γ, h1, h2, h3, h4, h5, fun k hk => ?_⟩
    rcases MaskPermutation.fin3_cases k with rfl | rfl | rfl
    · exact m0 hk
    · exact m1 hk
    · exact m2 hk

theorem pair_eq (u v w z : Rat) (h1 : u=w) (h2 : v=z) : (u, v)=(w, z) := by rw [h1, h2]

/-- The glued part does not depend on the corner order (mask reordered with the corners). -/
theorem inHull_permute (p : Order) (s : Triangle Rat) (g : Fin 3 → Bool) (x : Point Rat) :
    InHull (permute p s) (fun k => g (p.index k)) x ↔ InHull s g x := by
  obtain ⟨a, b, c⟩ := s
  cases p
  · rw [show permute Order.abc ⟨a, b, c⟩=⟨a, b, c⟩ from rfl, inHull_iff3, inHull_iff3]
    constructor <;> rintro ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
    · exact ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
    · exact ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
  · rw [show permute Order.acb ⟨a, b, c⟩=⟨a, c, b⟩ from rfl, inHull_iff3, inHull_iff3]
    constructor <;> rintro ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
    · exact ⟨α, γ, β, h1, h3, h2, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m0, m2, m1⟩
    · exact ⟨α, γ, β, h1, h3, h2, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m0, m2, m1⟩
  · rw [show permute Order.bac ⟨a, b, c⟩=⟨b, a, c⟩ from rfl, inHull_iff3, inHull_iff3]
    constructor <;> rintro ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
    · exact ⟨β, α, γ, h2, h1, h3, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m1, m0, m2⟩
    · exact ⟨β, α, γ, h2, h1, h3, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m1, m0, m2⟩
  · rw [show permute Order.bca ⟨a, b, c⟩=⟨b, c, a⟩ from rfl, inHull_iff3, inHull_iff3]
    constructor <;> rintro ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
    · exact ⟨γ, α, β, h3, h1, h2, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m2, m0, m1⟩
    · exact ⟨β, γ, α, h2, h3, h1, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m1, m2, m0⟩
  · rw [show permute Order.cab ⟨a, b, c⟩=⟨c, a, b⟩ from rfl, inHull_iff3, inHull_iff3]
    constructor <;> rintro ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
    · exact ⟨β, γ, α, h2, h3, h1, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m1, m2, m0⟩
    · exact ⟨γ, α, β, h3, h1, h2, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m2, m0, m1⟩
  · rw [show permute Order.cba ⟨a, b, c⟩=⟨c, b, a⟩ from rfl, inHull_iff3, inHull_iff3]
    constructor <;> rintro ⟨α, β, γ, h1, h2, h3, h4, h5, m0, m1, m2⟩
    · exact ⟨γ, β, α, h3, h2, h1, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m2, m1, m0⟩
    · exact ⟨γ, β, α, h3, h2, h1, by grind, by rw [h5]; exact pair_eq _ _ _ _ (by grind) (by grind), m2, m1, m0⟩

theorem closed_iff_inHull (s : Triangle Rat) (x : Point Rat) : Closed s x ↔ InHull s (fun _ => true) x := by
  constructor
  · rintro ⟨α, β, γ, h1, h2, h3, h4, h5⟩
    exact ⟨α, β, γ, h1, h2, h3, h4, h5, fun _ hk => Bool.noConfusion hk⟩
  · rintro ⟨α, β, γ, h1, h2, h3, h4, h5, _⟩
    exact ⟨α, β, γ, h1, h2, h3, h4, h5⟩

theorem closed_permute (p : Order) (s : Triangle Rat) (x : Point Rat) : Closed (permute p s) x ↔ Closed s x := by
  rw [closed_iff_inHull, closed_iff_inHull]
  exact inHull_permute p s (fun _ => true) x

theorem contact_permute (p p' : Order) (s t : Triangle Rat) (g : Fin 3 → Bool) :
    ContactGlued (permute p s) (permute p' t) (fun k => g (p.index k)) ↔ ContactGlued s t g := by
  unfold ContactGlued
  constructor
  · intro h x hs ht
    exact (inHull_permute p s g x).mp (h x ((closed_permute p s x).mpr hs) ((closed_permute p' t x).mpr ht))
  · intro h x hs ht
    exact (inHull_permute p s g x).mpr (h x ((closed_permute p s x).mp hs) ((closed_permute p' t x).mp ht))

theorem inHull_mono (s : Triangle Rat) (g g' : Fin 3 → Bool) (hle : ∀ k, g k=true → g' k=true)
    (x : Point Rat) (h : InHull s g x) : InHull s g' x := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨α, β, γ, h1, h2, h3, h4, h5, fun k hk => h6 k ?_⟩
  cases hg : g k
  · rfl
  · rw [hle k hg] at hk; exact Bool.noConfusion hk

/-! ### Strong acceptance in the original numbering -/

theorem strongRecords_of_strong (m : Mesh) (mask : List Bool) (hs : StrongTarget.check m mask=true) :
    MaskAdapter.check m mask=true ∧ StrongTreeChecker.check (records m (traversal m mask))=true := by
  rw [StrongTarget.check_eq, Bool.and_eq_true] at hs
  refine ⟨hs.1, ?_⟩
  have hw := hs.1
  simp only [MaskAdapter.check, Bool.and_eq_true] at hw
  simp only [StrongTreeChecker.check, Bool.and_eq_true]
  exact ⟨hw.2, hs.2⟩

theorem layout_facts (m : Mesh) (mask : List Bool) (r : List Visit) (hr : RouteValid m mask r)
    (q : Nat → Triangle Rat)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hpd : PairwiseDisjoint m.faces.length q) :
    (∀ i, i<(records m r).length → Develops (orderedLayout r q i) (DeterministicTreeChecker.face (records m r) i)) ∧
    PairwiseDisjoint (records m r).length (orderedLayout r q) := by
  obtain ⟨hlen, hsize, hpos, hroot, horder, hcount, hinv, hfor, hlink, hcover⟩ := hr
  have hr' : RouteValid m mask r := ⟨hlen, hsize, hpos, hroot, horder, hcount, hinv, hfor, hlink, hcover⟩
  constructor
  · intro i hi
    have hil : i<r.length := by simpa using hi
    rw [face_record m r i hil]
    exact develops_permute _ _ _ (hd _ (hinv i hil).1)
  · intro i j hi hj hij
    have hil : i<r.length := by simpa using hi
    have hjl : j<r.length := by simpa using hj
    have hsource : (visitAt r i).source≠(visitAt r j).source := by
      intro he; exact hij (route_source_injective m mask r hr' i j hil hjl he)
    exact (disjoint_permute _ _ _ _).mpr (hpd _ _ (hinv i hil).1 (hinv j hjl).1 hsource)

/-- **Strong acceptance gives closed contact only in the union-find glued part, in the
original numbering, for every development.** -/
theorem contact_of_strong (m : Mesh) (mask : List Bool) (hs : StrongTarget.check m mask=true)
    (q : Nat → Triangle Rat) (hg : MaskGlued m mask q)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hpd : PairwiseDisjoint m.faces.length q) :
    ∀ f g, f<m.faces.length → g<m.faces.length → f≠g →
      ContactGlued (q f) (q g) (fun c => meshGlueB m mask f g c.val) := by
  obtain ⟨hw, hst⟩ := strongRecords_of_strong m mask hs
  obtain ⟨hm, hr, _⟩ := (check_correct (K:=Rat) m mask).mp hw
  generalize hrdef : traversal m mask = r at hr hst
  have hall := ((StrongTreeChecker.check_correct_forall (K:=Rat) (records m r)).mp hst).2
  obtain ⟨hd', hpd'⟩ := layout_facts m mask r hr q hd hpd
  have hsc := hall (orderedLayout r q) ((maskGlued_iff_tree m mask r hr q).mp hg) hd' hpd'
  intro f g hf hg' hfg
  obtain ⟨hfi, hfs⟩ := hr.2.2.2.2.2.2.2.1 f hf
  obtain ⟨hgi, hgs⟩ := hr.2.2.2.2.2.2.2.1 g hg'
  have hlen := MeshGlue.records_length m r
  have hij : sourceToOrder r f≠sourceToOrder r g := fun he =>
    hfg (by rw [← hfs, ← hgs, he])
  have h1 := hsc _ _ (by rw [hlen]; exact hfi) (by rw [hlen]; exact hgi) hij
  have hgm : glueMask (records m r) (sourceToOrder r f) (sourceToOrder r g)=
      (fun k : Fin 3 => (fun c : Fin 3 => meshGlueB m mask f g c.val) ((visitAt r (sourceToOrder r f)).order.index k)) := by
    funext k
    rw [glueMask_eq_uf m mask r hm hr _ _ k hfi hgi, hfs, hgs]
  rw [hgm] at h1
  have h2 : orderedLayout r q (sourceToOrder r f)=permute (visitAt r (sourceToOrder r f)).order (q f) := by
    show permute _ (q (visitAt r (sourceToOrder r f)).source)=_; rw [hfs]
  have h3 : orderedLayout r q (sourceToOrder r g)=permute (visitAt r (sourceToOrder r g)).order (q g) := by
    show permute _ (q (visitAt r (sourceToOrder r g)).source)=_; rw [hgs]
  rw [h2, h3] at h1
  exact (contact_permute _ _ _ _ _).mp h1

/-- **Weak acceptance plus one development with original-numbering closed contact only in the
glued part gives strong acceptance.** -/
theorem strong_of_contact (m : Mesh) (mask : List Bool) (hw : MaskAdapter.check m mask=true)
    (q : Nat → Triangle Rat) (hg : MaskGlued m mask q)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hpd : PairwiseDisjoint m.faces.length q)
    (hc : ∀ f g, f<m.faces.length → g<m.faces.length → f≠g →
      ContactGlued (q f) (q g) (fun c => meshGlueB m mask f g c.val)) :
    StrongTarget.check m mask=true := by
  obtain ⟨hm, hr, _⟩ := (check_correct (K:=Rat) m mask).mp hw
  rw [StrongTarget.check_eq, hw, Bool.true_and]
  generalize hrdef : traversal m mask = r at hr ⊢
  have hv := records_valid m mask r hm hr
  obtain ⟨hd', hpd'⟩ := layout_facts m mask r hr q hd hpd
  have hstrong : StrongTreeChecker.check (records m r)=true := by
    apply (StrongTreeChecker.check_correct (K:=Rat) (records m r)).mpr
    refine ⟨hv, orderedLayout r q, (maskGlued_iff_tree m mask r hr q).mp hg, hd', hpd', ?_⟩
    intro i j hi hj hij
    have hlen := MeshGlue.records_length m r
    have hil : i<r.length := by rw [← hlen]; exact hi
    have hjl : j<r.length := by rw [← hlen]; exact hj
    have hsource : (visitAt r i).source≠(visitAt r j).source := by
      intro he; exact hij (route_source_injective m mask r hr i j hil hjl he)
    have hc' := (contact_permute (visitAt r i).order (visitAt r j).order _ _ _).mpr
      (hc _ _ (hr.2.2.2.2.2.2.1 i hil).1 (hr.2.2.2.2.2.2.1 j hjl).1 hsource)
    have hgm : (fun k : Fin 3 => (fun c : Fin 3 => meshGlueB m mask (visitAt r i).source (visitAt r j).source c.val)
        ((visitAt r i).order.index k))=glueMask (records m r) i j := by
      funext k; exact (glueMask_eq_uf m mask r hm hr i j k hil hjl).symm
    rw [hgm] at hc'
    exact hc'
  simp only [StrongTreeChecker.check, Bool.and_eq_true] at hstrong
  exact hstrong.2

/-! ### EXT's view mesh in terms of the full mesh -/

theorem getD_lt (A : List Nat) (i : Nat) (hi : i<A.length) : A.getD i 0=A[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem view_faces_length (m : Mesh) (A : List Nat) (R : List (Nat × Nat)) :
    (viewMeshA m A R).1.faces.length=A.length := by
  simp [viewMeshA]

theorem view_faceAt (m : Mesh) (A : List Nat) (R : List (Nat × Nat)) (i : Nat) (hi : i<A.length) :
    faceAt (viewMeshA m A R).1 i=faceAt m (A.getD i 0) := by
  simp [viewMeshA, faceAt, List.getD_eq_getElem?_getD, hi]

/-- Every view edge is the reindexed copy of a full edge inside `A`, with mask bit `isRetA R`. -/
theorem view_edge (m : Mesh) (A : List Nat) (R : List (Nat × Nat)) (k : Nat)
    (hk : k<(viewMeshA m A R).1.edges.length) :
    ∃ ei, ei<m.edges.length ∧ edgeInA A (edgeAt m ei)=true ∧
      edgeAt (viewMeshA m A R).1 k=reindex A (edgeAt m ei) ∧
      (viewMeshA m A R).2.getD k false=isRetA R (edgeAt m ei) := by
  have hkL : k<(m.edges.filter (edgeInA A)).length := by simpa [viewMeshA] using hk
  have hmem : (m.edges.filter (edgeInA A))[k]∈m.edges.filter (edgeInA A) := List.getElem_mem hkL
  rw [List.mem_filter] at hmem
  obtain ⟨ei, hei, heq⟩ := List.mem_iff_getElem.mp hmem.1
  have hE : edgeAt m ei=(m.edges.filter (edgeInA A))[k] := by
    simp [edgeAt, List.getD_eq_getElem?_getD, hei, heq]
  refine ⟨ei, hei, by rw [hE]; exact hmem.2, ?_, ?_⟩
  · rw [hE]; simp [viewMeshA, edgeAt, List.getD_eq_getElem?_getD, hkL]
  · rw [hE]; simp [viewMeshA, List.getD_eq_getElem?_getD, hkL]

/-- Every full edge inside `A` has a view copy. -/
theorem view_edge_of (m : Mesh) (A : List Nat) (R : List (Nat × Nat)) (ei : Nat)
    (hei : ei<m.edges.length) (hin : edgeInA A (edgeAt m ei)=true) :
    ∃ k, k<(viewMeshA m A R).1.edges.length ∧
      edgeAt (viewMeshA m A R).1 k=reindex A (edgeAt m ei) ∧
      (viewMeshA m A R).2.getD k false=isRetA R (edgeAt m ei) := by
  have hE : edgeAt m ei=m.edges[ei] := by simp [edgeAt, List.getD_eq_getElem?_getD, hei]
  have hmem : edgeAt m ei∈m.edges.filter (edgeInA A) := by
    rw [List.mem_filter, hE]; exact ⟨List.getElem_mem hei, hE ▸ hin⟩
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨k, by simpa [viewMeshA] using hk, ?_, ?_⟩
  · rw [← heq]; simp [viewMeshA, edgeAt, List.getD_eq_getElem?_getD, hk]
  · rw [← heq]; simp [viewMeshA, List.getD_eq_getElem?_getD, hk]

/-- The mask `M` restricted to the edges inside `A` (full numbering). -/
def maskIn (m : Mesh) (A : List Nat) (M : List Bool) : List Bool :=
  (List.range m.edges.length).map (fun ei => M.getD ei false && edgeInA A (edgeAt m ei))

theorem maskIn_getD (m : Mesh) (A : List Nat) (M : List Bool) (ei : Nat) (hei : ei<m.edges.length) :
    (maskIn m A M).getD ei false=(M.getD ei false && edgeInA A (edgeAt m ei)) := by
  simp [maskIn, List.getD_eq_getElem?_getD, hei]

/-- The view's retained edges are exactly the `M`-retained edges inside `A`. -/
def ViewMatches (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat)) : Prop :=
  ∀ ei, ei<m.edges.length → edgeInA A (edgeAt m ei)=true → isRetA R (edgeAt m ei)=M.getD ei false

theorem view_identified (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hvm : ViewMatches m M A R) {u w : Nat × Nat} (h : MeshIdentified m (maskIn m A M) u w) :
    MeshIdentified (viewMeshA m A R).1 (viewMeshA m A R).2 (A.idxOf u.1, u.2) (A.idxOf w.1, w.2) := by
  induction h with
  | refl c => exact MeshIdentified.refl _
  | left ei he hb =>
    rw [maskIn_getD m A M ei he, Bool.and_eq_true] at hb
    obtain ⟨k, hk, hek, hmk⟩ := view_edge_of m A R ei he hb.2
    rw [hvm ei he hb.2, hb.1] at hmk
    have := MeshIdentified.left (m:=(viewMeshA m A R).1) (mask:=(viewMeshA m A R).2) k hk hmk
    rw [hek] at this
    exact this
  | right ei he hb =>
    rw [maskIn_getD m A M ei he, Bool.and_eq_true] at hb
    obtain ⟨k, hk, hek, hmk⟩ := view_edge_of m A R ei he hb.2
    rw [hvm ei he hb.2, hb.1] at hmk
    have := MeshIdentified.right (m:=(viewMeshA m A R).1) (mask:=(viewMeshA m A R).2) k hk hmk
    rw [hek] at this
    exact this
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem subMask_in (m : Mesh) (M : List Bool) (A : List Nat) :
    SubMask m M (maskIn m A M) (fun h => A.contains h) := by
  intro ei he hb h0 h1
  rw [maskIn_getD m A M ei he, hb, Bool.true_and]
  simp only [edgeInA, Bool.and_eq_true]
  exact ⟨h0, h1⟩

/-- **Lemma 1.12 in the view numbering**: full gluing between faces of `A` is view gluing. -/
theorem glue_view (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat)) (r : List Visit)
    (hm : MeshValid m) (hr : RouteValid m M r) (hcd : CornersDistinct m)
    (hconn : SubtreeConnected m M (fun h => A.contains h)) (hvm : ViewMatches m M A R)
    (hmv : MeshValid (viewMeshA m A R).1) (hnd : A.Nodup) (hA : ∀ a, a∈A → a<m.faces.length)
    (i j c : Nat) (hi : i<A.length) (hj : j<A.length) (hc : c<3)
    (h : meshGlueB m M (A.getD i 0) (A.getD j 0) c=true) :
    meshGlueB (viewMeshA m A R).1 (viewMeshA m A R).2 i j c=true := by
  rw [getD_lt A i hi, getD_lt A j hj] at h
  rw [GluedPart.meshGlueB_iff m M hm _ _ c (hA _ (List.getElem_mem hi)) (hA _ (List.getElem_mem hj)) hc] at h
  obtain ⟨d, hd, hid⟩ := h
  have h2 := lemma112 m M (maskIn m A M) r hm hr hcd (fun h => A.contains h) hconn (subMask_in m M A)
    (by simp [List.getElem_mem hi]) (by simp [List.getElem_mem hj]) hid
  have h3 := view_identified m M A R hvm h2
  simp only [List.Nodup.idxOf_getElem hnd] at h3
  have hvl := view_faces_length m A R
  rw [GluedPart.meshGlueB_iff _ _ hmv i j c (by rw [hvl]; exact hi) (by rw [hvl]; exact hj) hc]
  exact ⟨d, hd, h3⟩

/-! ### The restriction theorem -/

/-- **Strong acceptance of the full mesh gives strong acceptance of a weakly accepted
assembly view** (prose Lemma 3.2 "only if", Lemma 1.12). -/
theorem strong_view_of_strong (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hs : StrongTarget.check m M=true) (hcd : CornersDistinct m)
    (hwv : MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2=true)
    (hnd : A.Nodup) (hA : ∀ a, a∈A → a<m.faces.length) (hvm : ViewMatches m M A R)
    (hconn : SubtreeConnected m M (fun h => A.contains h)) :
    StrongTarget.check (viewMeshA m A R).1 (viewMeshA m A R).2=true := by
  obtain ⟨hw, _⟩ := strongRecords_of_strong m M hs
  obtain ⟨hm, hr, q, hg, hd, hpd⟩ := (check_correct (K:=Rat) m M).mp hw
  obtain ⟨hmv, _, _⟩ := (check_correct (K:=Rat) _ _).mp hwv
  have hvl := view_faces_length m A R
  have hAi : ∀ i, i<A.length → A.getD i 0<m.faces.length := fun i hi => by
    rw [getD_lt A i hi]; exact hA _ (List.getElem_mem hi)
  have hidx : ∀ x, x∈A → A.getD (A.idxOf x) 0=x := fun x hx => by
    rw [getD_lt A _ (List.idxOf_lt_length_of_mem hx)]; exact List.getElem_idxOf _
  refine strong_of_contact _ _ hwv (fun i => q (A.getD i 0)) ?_ ?_ ?_ ?_
  · intro k hk hmk
    obtain ⟨ei, hei, hin, hek, hmk'⟩ := view_edge m A R k hk
    rw [hmk', hvm ei hei hin] at hmk
    have hge := hg ei hei hmk
    simp only [edgeInA, Bool.and_eq_true, List.contains_iff_mem] at hin
    show corner (q (A.getD (edgeAt (viewMeshA m A R).1 k).face0 0)) (edgeAt (viewMeshA m A R).1 k).left0=
        corner (q (A.getD (edgeAt (viewMeshA m A R).1 k).face1 0)) (edgeAt (viewMeshA m A R).1 k).left1 ∧
      corner (q (A.getD (edgeAt (viewMeshA m A R).1 k).face0 0)) (edgeAt (viewMeshA m A R).1 k).right0=
        corner (q (A.getD (edgeAt (viewMeshA m A R).1 k).face1 0)) (edgeAt (viewMeshA m A R).1 k).right1
    rw [hek]
    show corner (q (A.getD (A.idxOf (edgeAt m ei).face0) 0)) (edgeAt m ei).left0=
        corner (q (A.getD (A.idxOf (edgeAt m ei).face1) 0)) (edgeAt m ei).left1 ∧
      corner (q (A.getD (A.idxOf (edgeAt m ei).face0) 0)) (edgeAt m ei).right0=
        corner (q (A.getD (A.idxOf (edgeAt m ei).face1) 0)) (edgeAt m ei).right1
    rw [hidx _ hin.1, hidx _ hin.2]
    exact hge
  · intro i hi
    rw [hvl] at hi
    rw [view_faceAt m A R i hi]
    exact hd _ (hAi i hi)
  · intro i j hi hj hij
    rw [hvl] at hi hj
    apply hpd _ _ (hAi i hi) (hAi j hj)
    rw [getD_lt A i hi, getD_lt A j hj]
    intro he
    exact hij (List.Nodup.eq_of_getElem_eq hnd hi hj he)
  · intro i j hi hj hij
    rw [hvl] at hi hj
    have hne : A.getD i 0≠A.getD j 0 := by
      rw [getD_lt A i hi, getD_lt A j hj]
      intro he
      exact hij (List.Nodup.eq_of_getElem_eq hnd hi hj he)
    intro x hx1 hx2
    refine inHull_mono _ _ _ (fun k hk => ?_) x
      (contact_of_strong m M hs q hg hd hpd _ _ (hAi i hi) (hAi j hj) hne x hx1 hx2)
    exact glue_view m M A R _ hm hr hcd hconn hvm hmv hnd hA i j k.val hi hj k.isLt hk

/-- **NG on one assembly view from strong acceptance of the full mesh.** -/
theorem ngView_of_strong (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hs : StrongTarget.check m M=true) (hcd : CornersDistinct m)
    (hwv : MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2=true)
    (hnd : A.Nodup) (hA : ∀ a, a∈A → a<m.faces.length) (hvm : ViewMatches m M A R)
    (hconn : SubtreeConnected m M (fun h => A.contains h)) :
    Exterior.ngView m A R=true := by
  have h := strong_view_of_strong m M A R hs hcd hwv hnd hA hvm hconn
  rw [StrongTarget.check_eq, Bool.and_eq_true] at h
  exact h.2

end ConvexUnfolding.SectionI.Strong.Restrict
