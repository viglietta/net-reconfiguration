module

public import ConvexUnfolding.Nets.Strong.LemmaP

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The union-find glued part is SP's Lemma 1.7 glued part (goal 4 of SL3)

Module `ConvexUnfolding.Nets.Strong.GluedPart`,
namespace `ConvexUnfolding.SectionI.Strong.GluedPart`.

The design notes Lemma 1.7: for faces `f ≠ g` of a valid polytope and a cut tree, the glued
part is the whole common edge if `{f, g}` is a hinge, and otherwise at most one vertex. SL's
Lean glued part is the convex hull of the corners of `f` marked by the union-find glue mask
`MeshGlue.meshGlueB` (equal to SL's record-level `glueMask` by `MeshGlue.glueMask_original`).
This module proves the agreement in Lean, for every mesh satisfying three
polytope-facet conditions (stated as hypotheses; all three hold for the facets of a convex
polytope, none is proved here for the constructed body):

* `EdgeTwoFaces m` and `CornersDistinct m` (SL2's, `LemmaP`);
* `NoTwinFaces m` (new): two distinct faces never have all three corner points in common.

Proved:

* `meshGlueB_iff`: `meshGlueB m mask f g c = true ↔ ∃ d < 3, MeshIdentified m mask (f,c) (g,d)`;
* **`glue_hinge0` / `glue_hinge1`** (hinge pairs): for a retained labelled edge `ei` between
  `face0` and `face1`, the corners of `face0` marked against `face1` are exactly `left0` and
  `right0` (and symmetrically `left1`, `right1` for `face1` against `face0`); needs only
  `MeshValid` and `NoTwinFaces`;
* **`glue_nonhinge`** (non-hinge pairs): if no retained labelled edge joins `f` and `g`, at
  most one corner of `f` is marked against `g` (from Lemma P, `LemmaP.lemmaP_mesh`);
* `glueMask_hinge` / `glueMask_nonhinge`: the same statements for SL's record-level
  `glueMask` (through `glueMask_original`).

So on such meshes `InHull (q f) (meshGlueB m mask f g ·)` is the developed common edge for a
hinge pair, and a single developed corner or empty otherwise: exactly `ι(Γ(f,g))` of Lemma 1.7
(the wedge reading of the single vertex is the definition of the identification classes).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.GluedPart

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker
open ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.Strong.LemmaP

/-- Two distinct faces never have all three corner points in common (true for the facets of a
convex polytope). -/
def NoTwinFaces (m : Mesh) : Prop :=
  ∀ f g, f<m.faces.length → g<m.faces.length → f≠g →
    ¬ ∀ a : Fin 3, ∃ b : Fin 3, spatialCorner (faceAt m f).triangle a=spatialCorner (faceAt m g).triangle b

theorem meshGlueB_iff (m : Mesh) (mask : List Bool) (hm : MeshValid m) (f g c : Nat)
    (hf : f<m.faces.length) (hg : g<m.faces.length) (hc : c<3) :
    meshGlueB m mask f g c=true ↔ ∃ d, d<3 ∧ MeshIdentified m mask (f, c) (g, d) := by
  unfold meshGlueB
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, (uf_iff_mesh m mask hm f g c d hf hg hc hd).mp h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, (uf_iff_mesh m mask hm f g c d hf hg hc hd).mpr h⟩

theorem fin3_cases (a l r c : Fin 3) (hlr : l≠r) (hcl : c≠l) (hcr : c≠r) (hal : a≠l) (har : a≠r) : a=c := by
  apply Fin.ext
  have h1 : l.val≠r.val := fun h => hlr (Fin.ext h)
  have h2 : c.val≠l.val := fun h => hcl (Fin.ext h)
  have h3 : c.val≠r.val := fun h => hcr (Fin.ext h)
  have h4 : a.val≠l.val := fun h => hal (Fin.ext h)
  have h5 : a.val≠r.val := fun h => har (Fin.ext h)
  have := a.isLt; have := l.isLt; have := r.isLt; have := c.isLt
  omega

/-- A third corner of a hinge face identified with any corner of the other face makes the two
faces twins. -/
theorem no_third (m : Mesh) (mask : List Bool) (hm : MeshValid m) (htw : NoTwinFaces m)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hfg : f≠g)
    (l0 r0 l1 r1 c : Fin 3) (hlr : l0≠r0)
    (hl : spatialCorner (faceAt m f).triangle l0=spatialCorner (faceAt m g).triangle l1)
    (hr : spatialCorner (faceAt m f).triangle r0=spatialCorner (faceAt m g).triangle r1)
    (hcl : c≠l0) (hcr : c≠r0) (d : Nat) (h : MeshIdentified m mask (f, c.val) (g, d)) : False := by
  have hp := meshIdentified_point m mask hm _ _ h
  simp only [pointOf, fin3_val] at hp
  apply htw f g hf hg hfg
  intro a
  by_cases hal : a=l0
  · exact ⟨l1, by rw [hal]; exact hl⟩
  by_cases har : a=r0
  · exact ⟨r1, by rw [har]; exact hr⟩
  rw [fin3_cases a l0 r0 c hlr hcl hcr hal har]
  exact ⟨fin3 d, hp⟩

/-- **Hinge pair, first face**: the corners of `face0` glued to `face1` are exactly the two
hinge corners. -/
theorem glue_hinge0 (m : Mesh) (mask : List Bool) (hm : MeshValid m) (htw : NoTwinFaces m)
    (ei : Nat) (he : ei<m.edges.length) (hmask : mask.getD ei false=true) (c : Fin 3) :
    meshGlueB m mask (edgeAt m ei).face0 (edgeAt m ei).face1 c.val=true ↔
      (c=(edgeAt m ei).left0 ∨ c=(edgeAt m ei).right0) := by
  obtain ⟨hf0, hf1, hne, hlr, _, hl, hr⟩ := hm.2.2 ei he
  rw [meshGlueB_iff m mask hm _ _ _ hf0 hf1 c.isLt]
  constructor
  · rintro ⟨d, _, h⟩
    refine Classical.byContradiction fun hc => ?_
    exact no_third m mask hm htw _ _ hf0 hf1 hne _ _ _ _ c hlr hl hr
      (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e)) d h
  · rintro (h | h)
    · exact ⟨_, (edgeAt m ei).left1.isLt, by rw [h]; exact MeshIdentified.left ei he hmask⟩
    · exact ⟨_, (edgeAt m ei).right1.isLt, by rw [h]; exact MeshIdentified.right ei he hmask⟩

/-- **Hinge pair, second face**. -/
theorem glue_hinge1 (m : Mesh) (mask : List Bool) (hm : MeshValid m) (htw : NoTwinFaces m)
    (ei : Nat) (he : ei<m.edges.length) (hmask : mask.getD ei false=true) (c : Fin 3) :
    meshGlueB m mask (edgeAt m ei).face1 (edgeAt m ei).face0 c.val=true ↔
      (c=(edgeAt m ei).left1 ∨ c=(edgeAt m ei).right1) := by
  obtain ⟨hf0, hf1, hne, _, hlr, hl, hr⟩ := hm.2.2 ei he
  rw [meshGlueB_iff m mask hm _ _ _ hf1 hf0 c.isLt]
  constructor
  · rintro ⟨d, _, h⟩
    refine Classical.byContradiction fun hc => ?_
    exact no_third m mask hm htw _ _ hf1 hf0 (Ne.symm hne) _ _ _ _ c hlr hl.symm hr.symm
      (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e)) d h
  · rintro (h | h)
    · exact ⟨_, (edgeAt m ei).left0.isLt, by rw [h]; exact (MeshIdentified.left ei he hmask).symm⟩
    · exact ⟨_, (edgeAt m ei).right0.isLt, by rw [h]; exact (MeshIdentified.right ei he hmask).symm⟩

/-- **Non-hinge pair**: at most one corner of `f` is glued to `g` (Lemma P). -/
theorem glue_nonhinge (m : Mesh) (mask : List Bool) (r : List Visit) (hm : MeshValid m)
    (hr : RouteValid m mask r) (h2f : EdgeTwoFaces m) (hcd : CornersDistinct m)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hfg : f≠g)
    (hno : ∀ ei, ei<m.edges.length → mask.getD ei false=true →
      ¬(((edgeAt m ei).face0=f ∧ (edgeAt m ei).face1=g) ∨ ((edgeAt m ei).face0=g ∧ (edgeAt m ei).face1=f)))
    (c c' : Fin 3) (h1 : meshGlueB m mask f g c.val=true) (h2 : meshGlueB m mask f g c'.val=true) : c=c' := by
  obtain ⟨d, hd, i1⟩ := (meshGlueB_iff m mask hm f g _ hf hg c.isLt).mp h1
  obtain ⟨d', hd', i2⟩ := (meshGlueB_iff m mask hm f g _ hf hg c'.isLt).mp h2
  refine Classical.byContradiction fun hcc => ?_
  obtain ⟨ei, he, hb, hfaces⟩ := lemmaP_mesh m mask r hm hr h2f hcd f g hf hg hfg c c' ⟨d, hd⟩ ⟨d', hd'⟩ hcc i1 i2
  exact hno ei he hb hfaces

/-! ### SL's record-level glue mask -/

/-- Hinge pairs for SL's `glueMask` on the traversal records (original corner `c`). -/
theorem glueMask_hinge0 (m : Mesh) (mask : List Bool) (r : List Visit) (hm : MeshValid m)
    (hr : RouteValid m mask r) (htw : NoTwinFaces m)
    (ei : Nat) (he : ei<m.edges.length) (hmask : mask.getD ei false=true) (c : Fin 3) :
    glueMask (records m r) (sourceToOrder r (edgeAt m ei).face0) (sourceToOrder r (edgeAt m ei).face1)
        ((visitAt r (sourceToOrder r (edgeAt m ei).face0)).order.inverse.index c)=true ↔
      (c=(edgeAt m ei).left0 ∨ c=(edgeAt m ei).right0) := by
  obtain ⟨hf0, hf1, _⟩ := hm.2.2 ei he
  rw [glueMask_original m mask r hm hr _ _ c hf0 hf1]
  exact glue_hinge0 m mask hm htw ei he hmask c

/-- Non-hinge pairs for SL's `glueMask`: at most one marked corner. -/
theorem glueMask_nonhinge (m : Mesh) (mask : List Bool) (r : List Visit) (hm : MeshValid m)
    (hr : RouteValid m mask r) (h2f : EdgeTwoFaces m) (hcd : CornersDistinct m)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hfg : f≠g)
    (hno : ∀ ei, ei<m.edges.length → mask.getD ei false=true →
      ¬(((edgeAt m ei).face0=f ∧ (edgeAt m ei).face1=g) ∨ ((edgeAt m ei).face0=g ∧ (edgeAt m ei).face1=f)))
    (c c' : Fin 3)
    (h1 : glueMask (records m r) (sourceToOrder r f) (sourceToOrder r g)
      ((visitAt r (sourceToOrder r f)).order.inverse.index c)=true)
    (h2 : glueMask (records m r) (sourceToOrder r f) (sourceToOrder r g)
      ((visitAt r (sourceToOrder r f)).order.inverse.index c')=true) : c=c' := by
  rw [glueMask_original m mask r hm hr _ _ _ hf hg] at h1 h2
  exact glue_nonhinge m mask r hm hr h2f hcd f g hf hg hfg hno c c' h1 h2

end ConvexUnfolding.SectionI.Strong.GluedPart
