module

public import ConvexUnfolding.Nets.Strong.StrictCert

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Lemma P (a shared edge with both ends identified is a tree hinge) and the hinge certificate

Module `ConvexUnfolding.Nets.Strong.LemmaP`,
namespace `ConvexUnfolding.SectionI.Strong.LemmaP`.

The prose proof uses uniqueness of tree paths;
the Lean proof below uses SL's hinge climb `top`: the top face of a class is an ancestor, so if
`f` precedes `g` in the record order, the class of `g`'s corner must climb through
`parent g`, which therefore contains both classes; "no third face contains both" forces
`parent g = f`.

Proved:

* `top_face_le`: the face of `top input i k` is at most `i` (valid inputs);
* **`lemmaP_records`** (record level): `InputValid`, `f < g`, corners with
  `top f a = top g a'`, `top f b = top g b'`, `top f a ≠ top f b`, and no third face with
  corners in both classes ⇒ `parent input g = f`;
* `meshIdentified_point`: identified mesh corners are the same spatial point (from `EdgeValid`);
* **`lemmaP_mesh`** (original numbering): on a valid mesh with valid route, if no three distinct
  faces share two distinct spatial corner points (`EdgeTwoFaces`, true for the facets of a
  convex polytope) and the three corners of each face are distinct points (`CornersDistinct`),
  then two distinct faces with two distinct corners `a ≠ b` of `f` identified with corners of
  `g` are joined by a retained labelled edge;
* `glueCert_hinge` (STRONG_NOTION Lemma 1.8 in certificate form): a hinge pair whose third
  corners lie strictly on opposite sides of the hinge line has a `GlueCert` whose only zero
  comparisons are the two hinge corners.

Not formalized: Lemma F (fan lemma; it needs the face-angle sum `< 2π` at a strictly convex
vertex, an angle statement not available in core Lean here). See the design notes §5 for why
the certificate route of Theorem B⁺ does not need it.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.LemmaP

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.DeterministicTreeChecker
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.PropW (side)
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker
open ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.Strong.StrictCert (GlueCert)

/-! ### Record level -/

theorem climbStep_le (input : Input) (hv : InputValid input) (s : Nat × Nat) (hs : s.1<input.length) :
    (climbStep input s).1≤s.1 := by
  unfold climbStep
  split
  · exact Nat.le_refl _
  · rename_i h
    have := (hv.2.2 s.1 (by omega) hs).1
    simp only; omega

theorem climb_le (input : Input) (hv : InputValid input) :
    ∀ m (s : Nat × Nat), s.1<input.length → (climb input m s).1≤s.1 := by
  intro m
  induction m with
  | zero => intro s _; exact Nat.le_refl _
  | succ m ih =>
    intro s hs
    have h1 := climbStep_le input hv s hs
    exact Nat.le_trans (ih _ (by omega)) h1

theorem top_face_le (input : Input) (hv : InputValid input) (i k : Nat) (hi : i<input.length) :
    (top input i k).1≤i :=
  climb_le input hv input.length (i, k) hi

/-- **Lemma P, record level.** -/
theorem lemmaP_records (input : Input) (hv : InputValid input) (f g a b a' b' : Nat)
    (hg : g<input.length) (hfg : f<g) (ha' : a'<3) (hb' : b'<3)
    (h1 : top input f a=top input g a') (h2 : top input f b=top input g b')
    (hthird : ∀ h, h<input.length → h≠f → h≠g → ∀ c d, c<3 → d<3 →
      top input h c=top input f a → top input h d=top input f b → False) :
    parent input g=f := by
  have hf : f<input.length := by omega
  have hp := (hv.2.2 g (by omega) hg).1
  -- the class of `(g, k)` with `top g k = top f _` climbs through `parent g`
  have climbs : ∀ k, k<3 → ∀ c, top input g k=top input f c →
      ∃ k', k'<3 ∧ top input (parent input g) k'=top input f c := by
    intro k hk c he
    by_cases hstop : g=0 ∨ k=2
    · exfalso
      have hfix : climbStep input (g, k)=(g, k) := by simp [climbStep, hstop]
      have htop : top input g k=(g, k) := climb_fixed input _ hfix _
      have := top_face_le input hv f c hf
      rw [← he, htop] at this
      simp at this; omega
    · have hk01 : k=0 ∨ k=1 := by omega
      refine ⟨if k=0 then (left input g).val else (right input g).val, ?_, ?_⟩
      · split
        · exact (left input g).isLt
        · exact (right input g).isLt
      · rw [← top_hinge input hv g (by omega) hg k hk01, he]
  obtain ⟨c1, hc1, e1⟩ := climbs a' ha' a h1.symm
  obtain ⟨c2, hc2, e2⟩ := climbs b' hb' b h2.symm
  apply Classical.byContradiction
  intro hne
  exact hthird (parent input g) (by omega) hne (by omega) c1 c2 hc1 hc2 e1 e2

/-! ### Mesh level -/

/-- The spatial point of a mesh corner. -/
def pointOf (m : Mesh) (c : Nat × Nat) : RationalArea.Q3 := spatialCorner (faceAt m c.1).triangle (fin3 c.2)

theorem meshIdentified_point (m : Mesh) (mask : List Bool) (hm : MeshValid m) (c d : Nat × Nat)
    (h : MeshIdentified m mask c d) : pointOf m c=pointOf m d := by
  induction h with
  | refl => rfl
  | left ei he _ =>
    have := (hm.2.2 ei he).2.2.2.2.2.1
    simpa [pointOf, fin3_val] using this
  | right ei he _ =>
    have := (hm.2.2 ei he).2.2.2.2.2.2
    simpa [pointOf, fin3_val] using this
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- No three distinct faces share two distinct spatial corner points (a polytope edge lies in
exactly two facets). -/
def EdgeTwoFaces (m : Mesh) : Prop :=
  ∀ f g h, f<m.faces.length → g<m.faces.length → h<m.faces.length → f≠g → f≠h → g≠h →
    ∀ (p q : RationalArea.Q3), p≠q →
      (∃ a, spatialCorner (faceAt m f).triangle a=p) → (∃ a, spatialCorner (faceAt m f).triangle a=q) →
      (∃ a, spatialCorner (faceAt m g).triangle a=p) → (∃ a, spatialCorner (faceAt m g).triangle a=q) →
      (∃ a, spatialCorner (faceAt m h).triangle a=p) → (∃ a, spatialCorner (faceAt m h).triangle a=q) → False

/-- The three corners of every face are distinct points. -/
def CornersDistinct (m : Mesh) : Prop :=
  ∀ f, f<m.faces.length → ∀ a b : Fin 3, a≠b →
    spatialCorner (faceAt m f).triangle a≠spatialCorner (faceAt m f).triangle b

theorem pointOf_toMesh (m : Mesh) (r : List Visit) (i k : Nat) :
    pointOf m (toMesh r (i, k))=spatialCorner (faceAt m (visitAt r i).source).triangle
      ((visitAt r i).order.index (fin3 k)) := by
  simp [pointOf, toMesh, fin3_val]

/-- **Lemma P, original numbering.** -/
theorem lemmaP_mesh (m : Mesh) (mask : List Bool) (r : List Visit) (hm : MeshValid m)
    (hr : RouteValid m mask r) (h2f : EdgeTwoFaces m) (hcd : CornersDistinct m)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hfg : f≠g)
    (a b a' b' : Fin 3) (hab : a≠b)
    (ha : MeshIdentified m mask (f, a.val) (g, a'.val)) (hb : MeshIdentified m mask (f, b.val) (g, b'.val)) :
    ∃ ei, ei<m.edges.length ∧ mask.getD ei false=true ∧
      (((edgeAt m ei).face0=f ∧ (edgeAt m ei).face1=g) ∨ ((edgeAt m ei).face0=g ∧ (edgeAt m ei).face1=f)) := by
  have hv := records_valid m mask r hm hr
  have hlen := MeshGlue.records_length m r
  obtain ⟨hfi, hfs⟩ := hr.2.2.2.2.2.2.2.1 f hf
  obtain ⟨hgi, hgs⟩ := hr.2.2.2.2.2.2.2.1 g hg
  -- record corners
  have hrec : ∀ (x y : Nat × Nat), x.1<m.faces.length → y.1<m.faces.length → x.2<3 → y.2<3 →
      MeshIdentified m mask x y → top (records m r) (toRec r x).1 (toRec r x).2=top (records m r) (toRec r y).1 (toRec r y).2 := by
    intro x y hx hy hx2 hy2 h
    have hxi := (hr.2.2.2.2.2.2.2.1 x.1 hx).1
    have hyi := (hr.2.2.2.2.2.2.2.1 y.1 hy).1
    exact (top_eq_iff_identified _ hv _ _ _ _ (by rw [hlen]; exact hxi) (by rw [hlen]; exact hyi)
      (Fin.isLt _) (Fin.isLt _)).mpr (identified_of_mesh m mask r hr x y h)
  have tA := hrec _ _ hf hg a.isLt a'.isLt ha
  have tB := hrec _ _ hf hg b.isLt b'.isLt hb
  -- the two spatial points
  have hpq : pointOf m (f, a.val)≠pointOf m (f, b.val) := by
    simp only [pointOf, fin3_val]; exact hcd f hf a b hab
  have pa := meshIdentified_point m mask hm _ _ ha
  have pb := meshIdentified_point m mask hm _ _ hb
  -- a record face with corners in both classes is a third mesh face containing both points
  have key : ∀ h c d, h<r.length → c<3 → d<3 → h≠sourceToOrder r f → h≠sourceToOrder r g →
      top (records m r) h c=top (records m r) (toRec r (f, a.val)).1 (toRec r (f, a.val)).2 →
      top (records m r) h d=top (records m r) (toRec r (f, b.val)).1 (toRec r (f, b.val)).2 → False := by
    intro h c d hh hc hd hhf hhg ec ed
    have hsrc := hr.2.2.2.2.2.2.1 h hh
    have i1 : Identified (records m r) (h, c) (toRec r (f, a.val)) := (top_eq_iff_identified _ hv _ _ _ _ (by rw [hlen]; exact hh) (by rw [hlen]; exact hfi) hc
      (Fin.isLt _)).mp ec
    have i2 : Identified (records m r) (h, d) (toRec r (f, b.val)) := (top_eq_iff_identified _ hv _ _ _ _ (by rw [hlen]; exact hh) (by rw [hlen]; exact hfi) hd
      (Fin.isLt _)).mp ed
    have m1 := mesh_of_identified m mask r hr _ _ i1
    have m2 := mesh_of_identified m mask r hr _ _ i2
    rw [toMesh_toRec m mask r hr f a.val hf a.isLt] at m1
    rw [toMesh_toRec m mask r hr f b.val hf b.isLt] at m2
    have p1 := meshIdentified_point m mask hm _ _ m1
    have p2 := meshIdentified_point m mask hm _ _ m2
    rw [pointOf_toMesh] at p1 p2
    have hF : (visitAt r h).source≠f := by
      intro he; apply hhf; rw [← he]; exact hsrc.2.symm
    have hG : (visitAt r h).source≠g := by
      intro he; apply hhg; rw [← he]; exact hsrc.2.symm
    exact h2f f g _ hf hg hsrc.1 hfg (Ne.symm hF) (Ne.symm hG) _ _ hpq
      ⟨a, by simp [pointOf, fin3_val]⟩ ⟨b, by simp [pointOf, fin3_val]⟩
      ⟨a', by rw [pa]; simp [pointOf, fin3_val]⟩ ⟨b', by rw [pb]; simp [pointOf, fin3_val]⟩
      ⟨_, p1⟩ ⟨_, p2⟩
  -- the record-level lemma, in the right order
  have hfg' : sourceToOrder r f≠sourceToOrder r g := fun he => hfg (route_inverse_injective m mask r hr f g hf hg he)
  have hadj : (parent (records m r) (sourceToOrder r g)=sourceToOrder r f ∧ sourceToOrder r f<sourceToOrder r g) ∨
      (parent (records m r) (sourceToOrder r f)=sourceToOrder r g ∧ sourceToOrder r g<sourceToOrder r f) := by
    rcases Nat.lt_or_gt_of_ne hfg' with hlt | hlt
    · left
      refine ⟨?_, hlt⟩
      exact lemmaP_records (records m r) hv _ _ _ _ _ _ (by rw [hlen]; exact hgi) hlt (Fin.isLt _) (Fin.isLt _)
        tA tB (fun h hh h1 h2 c d hc hd ec ed => key h c d (by rwa [hlen] at hh) hc hd h1 h2 ec ed)
    · right
      refine ⟨?_, hlt⟩
      exact lemmaP_records (records m r) hv _ _ _ _ _ _ (by rw [hlen]; exact hfi) hlt (Fin.isLt _) (Fin.isLt _)
        tA.symm tB.symm (fun h hh h1 h2 c d hc hd ec ed => key h c d (by rwa [hlen] at hh) hc hd h2 h1
          (ec.trans tA.symm) (ed.trans tB.symm))
  -- the hinge of the child is a retained labelled edge between the two faces
  have edge_of : ∀ u w, u<r.length → 0<u → (visitAt r u).parent=w → ∃ ei, ei<m.edges.length ∧
      mask.getD ei false=true ∧ (((edgeAt m ei).face0=(visitAt r w).source ∧ (edgeAt m ei).face1=(visitAt r u).source) ∨
        ((edgeAt m ei).face0=(visitAt r u).source ∧ (edgeAt m ei).face1=(visitAt r w).source)) := by
    intro u w hu hu0 hpw
    obtain ⟨_, he, hb, hc⟩ := hr.2.2.2.2.2.2.2.2.1 u hu0 hu
    refine ⟨_, he, hb, ?_⟩
    rw [hpw] at hc
    rcases hc with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩
  rcases hadj with ⟨hp, hlt⟩ | ⟨hp, hlt⟩
  · rw [parent_record m r _ hgi] at hp
    obtain ⟨ei, he, hb, hfaces⟩ := edge_of _ _ hgi (by omega) hp
    rw [hfs, hgs] at hfaces
    exact ⟨ei, he, hb, hfaces⟩
  · rw [parent_record m r _ hfi] at hp
    obtain ⟨ei, he, hb, hfaces⟩ := edge_of _ _ hfi (by omega) hp
    rw [hfs, hgs] at hfaces
    exact ⟨ei, he, hb, hfaces.symm⟩

/-! ### Lemma 1.8 in certificate form -/

/-- **Hinge pairs** (STRONG_NOTION Lemma 1.8): if two triangles share the hinge corners `s.a, s.b`
(as `t.a, t.b`, both marked by `g`) and their third corners lie strictly on opposite sides of
the hinge line, the hinge line is a certificate whose only zeros are the identified hinge corners. -/
theorem glueCert_hinge (s t : Triangle Rat) (g : Fin 3 → Bool) (hga : g 0=true) (hgb : g 1=true)
    (hta : t.a=s.a) (htb : t.b=s.b)
    (hs : side (s.b.1-s.a.1, s.b.2-s.a.2) s.a s.c<0) (ht : 0<side (s.b.1-s.a.1, s.b.2-s.a.2) s.a t.c) :
    GlueCert (s.b.1-s.a.1, s.b.2-s.a.2) s.a s t g := by
  have za : side (s.b.1-s.a.1, s.b.2-s.a.2) s.a s.a=0 := by
    show (s.b.1-s.a.1)*(s.a.2-s.a.2)-(s.b.2-s.a.2)*(s.a.1-s.a.1)=0; grind
  have zb : side (s.b.1-s.a.1, s.b.2-s.a.2) s.a s.b=0 := by
    show (s.b.1-s.a.1)*(s.b.2-s.a.2)-(s.b.2-s.a.2)*(s.b.1-s.a.1)=0; grind
  refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩
  · rcases ClosedContact.fin3_cases k with rfl|rfl|rfl
    · show side _ _ s.a≤0; rw [za]; exact Rat.le_refl
    · show side _ _ s.b≤0; rw [zb]; exact Rat.le_refl
    · exact Rat.le_of_lt hs
  · rcases ClosedContact.fin3_cases k with rfl|rfl|rfl
    · show 0≤side _ _ t.a; rw [hta, za]; exact Rat.le_refl
    · show 0≤side _ _ t.b; rw [htb, zb]; exact Rat.le_refl
    · exact Rat.le_of_lt ht
  · rcases ClosedContact.fin3_cases k with rfl|rfl|rfl
    · exact ⟨0, hga, hta.symm⟩
    · exact ⟨1, hgb, htb.symm⟩
    · exact absurd hk (Rat.ne_of_gt ht)

end ConvexUnfolding.SectionI.Strong.LemmaP
