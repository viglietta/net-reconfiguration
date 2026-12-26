module

public import ConvexUnfolding.Nets.Strong.GluedPart
public import ConvexUnfolding.Nets.Strong.BodyCorners
public import ConvexUnfolding.Input.HullVertices
public import ConvexUnfolding.Input.HullFacetUniqueness
public import ConvexUnfolding.Input.HullEdgeIncidence
public import ConvexUnfolding.Input.BinaryHullSupport
public import ConvexUnfolding.Input.TriangleEdges
public import ConvexUnfolding.Nets.PropW.BodyView

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `NoTwinFaces` and `EdgeTwoFaces` for every mesh built by `meshFromData`, hence for the body

Module `ConvexUnfolding.Nets.Strong.BodyFacets`,
namespace `ConvexUnfolding.SectionI.Strong.BodyFacets`.

Proved (for any `d` with `meshFromData d = some m`; no convexity argument is needed beyond what
`meshFromData` itself checks):

* `points_nodup`: the listed vertices are pairwise distinct (`hullFacets` checks `vs.Nodup`);
* `corner_label`: corner `a` of face `f` is the listed point of the `a`-th label of facet `f`;
* **`noTwin_of_mesh`**: `GluedPart.NoTwinFaces m` (two faces with the same three corner points
  have the same label triple, so they coincide since the facet list is duplicate-free);
* **`edgeTwo_of_mesh`**: `LemmaP.EdgeTwoFaces m` (two distinct points shared by three distinct
  faces give an edge label of `edgeLabels` incident to three facets, but `makeEdge` admits exactly
  two);
* **`body_noTwin`, `body_edgeTwo`**: the same for `meshOf (Con.bodyData H x)` under
  `TheoremVSpec (Con.bodyData H)`;
* **`body_glue_hinge0`, `body_glue_nonhinge`**: SL3's `GluedPart` statements for the body with
  only the route hypothesis left (so on the body the union-find glued part of a pair is the
  developed hinge edge, one corner, or empty: Lemma 1.7 for the body).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.BodyFacets

open ConvexUnfolding.MaskAdapter (Mesh MeshValid faceAt edgeAt)
open ConvexUnfolding.BinaryTarget (FacetLabel containsVertex edgeLabels faceLabels meshFromData incident
  points pointAt spatialFace)
open ConvexUnfolding.ConnectedDevelopment (spatialCorner)
open ConvexUnfolding.MaskPermutation (fin3_cases)
open ConvexUnfolding.SectionI.Strong.GluedPart (NoTwinFaces)
open ConvexUnfolding.SectionI.Strong.LemmaP (EdgeTwoFaces CornersDistinct)
open ConvexUnfolding.SectionI.Strong.MeshGlue (meshGlueB)
open ConvexUnfolding.SectionI.PropW.BodyView (edge_incident edge_of_label facets_strict facets_nodup)
open ConvexUnfolding.SectionI.PropW.ViewValid (getD_eq_getElem')

/-- The `a`-th label of a facet. -/
def labAt (F : FacetLabel) (a : Fin 3) : Nat := if a.val=0 then F.a else if a.val=1 then F.b else F.c

theorem labAt_cases (F : FacetLabel) (a : Fin 3) : labAt F a=F.a ∨ labAt F a=F.b ∨ labAt F a=F.c := by
  rcases fin3_cases a with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

section Mesh
variable (d : BinaryTarget.Data) (m : Mesh) (hm : meshFromData d=some m)
include hm

theorem points_nodup : (points d).Nodup := by
  obtain ⟨hhull, _, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  exact (HullVertices.hullFacets_input_checks _ _ hhull).1.2

theorem faces_length : m.faces.length=(faceLabels d).length := by
  obtain ⟨_, hfaces, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  rw [hfaces, List.length_map]
  exact (List.length_map _).symm

theorem label_bounds (F : FacetLabel) (hF : F∈faceLabels d) : F.a<F.b ∧ F.b<F.c ∧ F.c<(points d).length := by
  obtain ⟨hhull, _, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  exact (BinaryTarget.mem_candidates _ F).mp ((BinaryTarget.hullFacets_membership _ _ hhull F).mp hF).1

theorem corner_label (f : Nat) (hf : f<m.faces.length) (a : Fin 3) :
    spatialCorner (faceAt m f).triangle a=pointAt (points d) (labAt ((faceLabels d).getD f ⟨0,0,0⟩) a) := by
  obtain ⟨_, hfaces, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  have hf' : f<d.faces.length := by rw [hfaces, List.length_map] at hf; exact hf
  have hfa : faceAt m f=spatialFace (points d) d.faces[f] := by
    show m.faces.getD f MaskAdapter.defaultFace=_
    rw [hfaces, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hf']
    rfl
  have hla : (faceLabels d).getD f ⟨0,0,0⟩=d.faces[f].label := by
    show (d.faces.map BinaryTarget.FaceCode.label).getD f _=_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hf']
    rfl
  rw [hfa, hla]
  rcases fin3_cases a with rfl|rfl|rfl <;> rfl

/-- Facet `f` (in range) is a member with its label bounds. -/
theorem facet_mem (f : Nat) (hf : f<m.faces.length) :
    (faceLabels d).getD f ⟨0,0,0⟩∈faceLabels d := by
  rw [faces_length d m hm] at hf
  rw [getD_eq_getElem' _ _ _ hf]; exact List.getElem_mem hf

theorem labAt_lt (f : Nat) (hf : f<m.faces.length) (a : Fin 3) :
    labAt ((faceLabels d).getD f ⟨0,0,0⟩) a<(points d).length := by
  have hb := label_bounds d m hm _ (facet_mem d m hm f hf)
  rcases labAt_cases ((faceLabels d).getD f ⟨0,0,0⟩) a with h|h|h <;> rw [h] <;> omega

/-- Equal corner points of two faces have equal labels. -/
theorem label_of_corner (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (a b : Fin 3)
    (h : spatialCorner (faceAt m f).triangle a=spatialCorner (faceAt m g).triangle b) :
    labAt ((faceLabels d).getD f ⟨0,0,0⟩) a=labAt ((faceLabels d).getD g ⟨0,0,0⟩) b := by
  rw [corner_label d m hm f hf, corner_label d m hm g hg] at h
  exact HullEdgeIncidence.pointAt_index_injective _ (points_nodup d m hm) _ _
    (labAt_lt d m hm f hf a) (labAt_lt d m hm g hg b) h

/-- **No twin faces** in a mesh built by `meshFromData`. -/
theorem noTwin_of_mesh : NoTwinFaces m := by
  intro f g hf hg hfg h
  have hF := label_bounds d m hm _ (facet_mem d m hm f hf)
  have hG := label_bounds d m hm _ (facet_mem d m hm g hg)
  have key : ∀ a : Fin 3, labAt ((faceLabels d).getD f ⟨0,0,0⟩) a=((faceLabels d).getD g ⟨0,0,0⟩).a ∨
      labAt ((faceLabels d).getD f ⟨0,0,0⟩) a=((faceLabels d).getD g ⟨0,0,0⟩).b ∨
      labAt ((faceLabels d).getD f ⟨0,0,0⟩) a=((faceLabels d).getD g ⟨0,0,0⟩).c := by
    intro a
    obtain ⟨b, hb⟩ := h a
    rw [label_of_corner d m hm f g hf hg a b hb]
    exact labAt_cases _ b
  have k0 : ((faceLabels d).getD f ⟨0,0,0⟩).a=((faceLabels d).getD g ⟨0,0,0⟩).a ∨
      ((faceLabels d).getD f ⟨0,0,0⟩).a=((faceLabels d).getD g ⟨0,0,0⟩).b ∨
      ((faceLabels d).getD f ⟨0,0,0⟩).a=((faceLabels d).getD g ⟨0,0,0⟩).c := key 0
  have k1 : ((faceLabels d).getD f ⟨0,0,0⟩).b=((faceLabels d).getD g ⟨0,0,0⟩).a ∨
      ((faceLabels d).getD f ⟨0,0,0⟩).b=((faceLabels d).getD g ⟨0,0,0⟩).b ∨
      ((faceLabels d).getD f ⟨0,0,0⟩).b=((faceLabels d).getD g ⟨0,0,0⟩).c := key 1
  have k2 : ((faceLabels d).getD f ⟨0,0,0⟩).c=((faceLabels d).getD g ⟨0,0,0⟩).a ∨
      ((faceLabels d).getD f ⟨0,0,0⟩).c=((faceLabels d).getD g ⟨0,0,0⟩).b ∨
      ((faceLabels d).getD f ⟨0,0,0⟩).c=((faceLabels d).getD g ⟨0,0,0⟩).c := key 2
  have heq : (faceLabels d).getD f ⟨0,0,0⟩=(faceLabels d).getD g ⟨0,0,0⟩ := by
    generalize (faceLabels d).getD f ⟨0,0,0⟩=F at hF k0 k1 k2
    generalize (faceLabels d).getD g ⟨0,0,0⟩=G at hG k0 k1 k2
    obtain ⟨a, b, c⟩ := F
    obtain ⟨a', b', c'⟩ := G
    simp only at k0 k1 k2 hF hG
    have e1 : a=a' := by omega
    have e2 : b=b' := by omega
    have e3 : c=c' := by omega
    subst e1 e2 e3; rfl
  rw [faces_length d m hm] at hf hg
  exact hfg ((List.Nodup.getD_inj hf hg (facets_nodup d m hm)).mp heq)

/-- **Three distinct faces never share two distinct corner points** in a mesh built by
`meshFromData`. -/
theorem edgeTwo_of_mesh : EdgeTwoFaces m := by
  intro f g h hf hg hh hfg hfh hgh p q hpq ⟨a1, hp1⟩ ⟨a2, hq1⟩ ⟨a3, hp2⟩ ⟨a4, hq2⟩ ⟨a5, hp3⟩ ⟨a6, hq3⟩
  have hlen := faces_length d m hm
  -- the two labels
  have i2 := label_of_corner d m hm f g hf hg a1 a3 (hp1.trans hp2.symm)
  have j2 := label_of_corner d m hm f g hf hg a2 a4 (hq1.trans hq2.symm)
  have i3 := label_of_corner d m hm f h hf hh a1 a5 (hp1.trans hp3.symm)
  have j3 := label_of_corner d m hm f h hf hh a2 a6 (hq1.trans hq3.symm)
  generalize hi : labAt ((faceLabels d).getD f ⟨0,0,0⟩) a1=i at i2 i3
  generalize hj : labAt ((faceLabels d).getD f ⟨0,0,0⟩) a2=j at j2 j3
  have hij : i≠j := by
    intro e
    apply hpq
    rw [← hp1, ← hq1, corner_label d m hm f hf, corner_label d m hm f hf, hi, hj, e]
  -- containment of both labels in a facet
  have cont : ∀ k, k<m.faces.length → ∀ b b' : Fin 3, labAt ((faceLabels d).getD k ⟨0,0,0⟩) b=i →
      labAt ((faceLabels d).getD k ⟨0,0,0⟩) b'=j →
      containsVertex ((faceLabels d).getD k ⟨0,0,0⟩) (min i j)=true ∧
      containsVertex ((faceLabels d).getD k ⟨0,0,0⟩) (max i j)=true := by
    intro k _ b b' hb hb'
    have c1 := labAt_cases ((faceLabels d).getD k ⟨0,0,0⟩) b
    have c2 := labAt_cases ((faceLabels d).getD k ⟨0,0,0⟩) b'
    rw [hb] at c1
    rw [hb'] at c2
    refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
    · by_cases hle : i≤j
      · rw [Nat.min_eq_left hle]; exact c1
      · rw [Nat.min_eq_right (by omega)]; exact c2
    · by_cases hle : i≤j
      · rw [Nat.max_eq_right hle]; exact c2
      · rw [Nat.max_eq_left (by omega)]; exact c1
  have cf := cont f hf a1 a2 hi hj
  have cg := cont g hg a3 a4 i2.symm j2.symm
  have ch := cont h hh a5 a6 i3.symm j3.symm
  -- the label is an edge label
  have hlt : min i j<max i j := by
    by_cases hle : i≤j
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; omega
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; omega
  have hfm := facet_mem d m hm f hf
  have hstr := facets_strict d m hm _ hfm
  have hmem : (min i j, max i j)∈edgeLabels (faceLabels d) := by
    rw [TriangleEdges.mem_edgeLabels_iff]
    exact ⟨_, hfm, (ConvexUnfolding.SectionI.CanB.facet_pair_iff _ hstr.1 hstr.2 _).mpr ⟨hlt, cf.1, cf.2⟩⟩
  obtain ⟨k, hk, hkℓ⟩ := edge_of_label d m hm _ hmem
  have hinc := edge_incident d m hm k hk
  rw [hkℓ] at hinc
  have inI : ∀ x, x<m.faces.length → containsVertex ((faceLabels d).getD x ⟨0,0,0⟩) (min i j)=true →
      containsVertex ((faceLabels d).getD x ⟨0,0,0⟩) (max i j)=true →
      (x=m.edges[k].face0 ∨ x=m.edges[k].face1) := by
    intro x hx c1 c2
    have : x∈incident (faceLabels d) (min i j, max i j) :=
      (HullEdgeIncidence.mem_incident_iff _ _ _).mpr ⟨by rw [← hlen]; exact hx, c1, c2⟩
    rw [hinc] at this
    simpa using this
  have xf := inI f hf cf.1 cf.2
  have xg := inI g hg cg.1 cg.2
  have xh := inI h hh ch.1 ch.2
  omega

end Mesh

/-! ### The constructed body -/

section Body
variable (H : Interface.W → Nat) (hV : Interface.TheoremVSpec (Con.bodyData H))
  (x : Interface.W) (src : BinarySource.Source) (hp : BinarySource.parse x=some src)
include hV hp

theorem body_mesh : ∃ m, meshFromData (Con.bodyData H x)=some m ∧ Interface.meshOf (Con.bodyData H x)=m := by
  obtain ⟨_, hs, _⟩ := hV x src hp
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨m, hm, by unfold Interface.meshOf; rw [hm]; rfl⟩

theorem body_noTwin : NoTwinFaces (Interface.meshOf (Con.bodyData H x)) := by
  obtain ⟨m, hm, he⟩ := body_mesh H hV x src hp
  rw [he]; exact noTwin_of_mesh _ m hm

theorem body_edgeTwo : EdgeTwoFaces (Interface.meshOf (Con.bodyData H x)) := by
  obtain ⟨m, hm, he⟩ := body_mesh H hV x src hp
  rw [he]; exact edgeTwo_of_mesh _ m hm

theorem body_valid : MeshValid (Interface.meshOf (Con.bodyData H x)) := by
  obtain ⟨m, hm, he⟩ := body_mesh H hV x src hp
  rw [he]; exact BinaryTarget.meshFromData_valid _ m hm

/-- **Hinge pairs of the body**: the glued corners of the two faces of a retained edge are exactly
its two ends. -/
theorem body_glue_hinge0 (mask : List Bool) (ei : Nat)
    (he : ei<(Interface.meshOf (Con.bodyData H x)).edges.length) (hmask : mask.getD ei false=true) (c : Fin 3) :
    meshGlueB (Interface.meshOf (Con.bodyData H x)) mask (edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face0
        (edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face1 c.val=true ↔
      (c=(edgeAt (Interface.meshOf (Con.bodyData H x)) ei).left0 ∨
        c=(edgeAt (Interface.meshOf (Con.bodyData H x)) ei).right0) :=
  GluedPart.glue_hinge0 _ mask (body_valid H hV x src hp) (body_noTwin H hV x src hp) ei he hmask c

/-- **Non-hinge pairs of the body**: at most one glued corner (Lemma 1.7 for the body). -/
theorem body_glue_nonhinge (mask : List Bool) (r : List MaskAdapter.Visit)
    (hr : MaskAdapter.RouteValid (Interface.meshOf (Con.bodyData H x)) mask r)
    (f g : Nat) (hf : f<(Interface.meshOf (Con.bodyData H x)).faces.length)
    (hg : g<(Interface.meshOf (Con.bodyData H x)).faces.length) (hfg : f≠g)
    (hno : ∀ ei, ei<(Interface.meshOf (Con.bodyData H x)).edges.length → mask.getD ei false=true →
      ¬(((edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face0=f ∧ (edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face1=g) ∨
        ((edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face0=g ∧ (edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face1=f)))
    (c c' : Fin 3) (h1 : meshGlueB (Interface.meshOf (Con.bodyData H x)) mask f g c.val=true)
    (h2 : meshGlueB (Interface.meshOf (Con.bodyData H x)) mask f g c'.val=true) : c=c' :=
  GluedPart.glue_nonhinge _ mask r (body_valid H hV x src hp) hr (body_edgeTwo H hV x src hp)
    (BodyCorners.body_cornersDistinct H hV x src hp) f g hf hg hfg hno c c' h1 h2

end Body

end ConvexUnfolding.SectionI.Strong.BodyFacets
