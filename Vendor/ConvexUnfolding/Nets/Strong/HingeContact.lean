module

public import ConvexUnfolding.Nets.Strong.BodyFacets
public import ConvexUnfolding.Nets.Strong.StrongRestrict
public import ConvexUnfolding.Nets.Strong.FanOrder
public import ConvexUnfolding.Development.CanonicalTreeUnfolding
public import ConvexUnfolding.Development.RationalDevelopmentCertificate
public import ConvexUnfolding.Development.SpatialDevelopmentCertificate

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Hinge pairs are automatically glued correctly in every disjoint development

Module `ConvexUnfolding.Nets.Strong.HingeContact`,
namespace `ConvexUnfolding.SectionI.Strong.HingeContact`.

Proved (over `ℚ`):

* `closed_hingeView`: viewing a triangle from one of its edges does not change its closed set;
* `segment_of_opposite`: two closed triangles on a common edge `PQ` with their third corners strictly
  on opposite sides meet only on the segment `PQ`;
* **`hinge_contactGlued`**: two nondegenerate triangles with interiors disjoint that share an edge
  (corners `a, b` of `s` equal corners `c, d` of `t`) are `ContactGlued` for the mask `{a, b}` (the
  opposite-side placement is derived from disjointness through the inherited
  `disjoint_shared_edge_opposite`, so it is not a hypothesis, unlike SL2's `glueCert_hinge`);
* `develop_nondegenerate`: a face of a valid mesh developed with `Develops` is nondegenerate;
* **`hinge_pair_contact0`, `hinge_pair_contact1`**: in any mesh with `MeshValid` and `NoTwinFaces`,
  for every `MaskGlued`, `Develops`, `PairwiseDisjoint` development and every retained edge, the two
  faces of the edge (in both orders) are `ContactGlued` with the union-find glued mask `meshGlueB`;
* **`body_hinge_contact`**: the same for the constructed body under `TheoremVSpec`, in the
  orientation-free form used by `StrongForwardContactSpec` (any ordered pair `f, g` that a retained
  edge joins).

So the hinge class of `StrongForwardContactSpec` needs no geometric input beyond the development
that the weak check already supplies.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.HingeContact

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.MaskAdapter (Mesh MeshValid MaskGlued faceAt edgeAt)
open ConvexUnfolding.SectionI.Strong.ClosedContact (ContactGlued InHull pick fin3_cases)
open ConvexUnfolding.SectionI.Strong.MeshGlue (meshGlueB)
open ConvexUnfolding.SectionI.Strong.GluedPart (NoTwinFaces glue_hinge0 glue_hinge1)

/-! ### Closed sets under corner permutations -/

theorem closed_swap12 (A B C x : Point Rat) (h : Closed (⟨A, B, C⟩ : Triangle Rat) x) :
    Closed (⟨B, A, C⟩ : Triangle Rat) x := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨β, α, γ, h2, h1, h3, by grind, ?_⟩
  rw [h5]; show (_, _)=(_, _); ext <;> simp only <;> grind

theorem closed_swap23 (A B C x : Point Rat) (h : Closed (⟨A, B, C⟩ : Triangle Rat) x) :
    Closed (⟨A, C, B⟩ : Triangle Rat) x := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨α, γ, β, h1, h3, h2, by grind, ?_⟩
  rw [h5]; show (_, _)=(_, _); ext <;> simp only <;> grind

theorem hingeView_cases (s : Triangle Rat) (a b : Fin 3) (hab : a≠b) :
    (hingeView s a b=⟨s.a, s.b, s.c⟩ ∧ corner s a=s.a ∧ corner s b=s.b) ∨
    (hingeView s a b=⟨s.b, s.a, s.c⟩ ∧ corner s a=s.b ∧ corner s b=s.a) ∨
    (hingeView s a b=⟨s.a, s.c, s.b⟩ ∧ corner s a=s.a ∧ corner s b=s.c) ∨
    (hingeView s a b=⟨s.c, s.a, s.b⟩ ∧ corner s a=s.c ∧ corner s b=s.a) ∨
    (hingeView s a b=⟨s.b, s.c, s.a⟩ ∧ corner s a=s.b ∧ corner s b=s.c) ∨
    (hingeView s a b=⟨s.c, s.b, s.a⟩ ∧ corner s a=s.c ∧ corner s b=s.b) := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl
  all_goals first | exact absurd rfl hab | skip
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

theorem closed_eta (s : Triangle Rat) (x : Point Rat) : Closed (⟨s.a, s.b, s.c⟩ : Triangle Rat) x ↔ Closed s x := by
  cases s; exact Iff.rfl

theorem closed_hingeView (s : Triangle Rat) (a b : Fin 3) (hab : a≠b) (x : Point Rat) :
    Closed (hingeView s a b) x ↔ Closed s x := by
  rw [← closed_eta s x]
  rcases hingeView_cases s a b hab with ⟨h, _⟩|⟨h, _⟩|⟨h, _⟩|⟨h, _⟩|⟨h, _⟩|⟨h, _⟩ <;> rw [h]
  · exact ⟨closed_swap12 _ _ _ x, closed_swap12 _ _ _ x⟩
  · exact ⟨closed_swap23 _ _ _ x, closed_swap23 _ _ _ x⟩
  · exact ⟨fun h => closed_swap23 _ _ _ x (closed_swap12 _ _ _ x h),
      fun h => closed_swap12 _ _ _ x (closed_swap23 _ _ _ x h)⟩
  · exact ⟨fun h => closed_swap12 _ _ _ x (closed_swap23 _ _ _ x h),
      fun h => closed_swap23 _ _ _ x (closed_swap12 _ _ _ x h)⟩
  · exact ⟨fun h => closed_swap12 _ _ _ x (closed_swap23 _ _ _ x (closed_swap12 _ _ _ x h)),
      fun h => closed_swap12 _ _ _ x (closed_swap23 _ _ _ x (closed_swap12 _ _ _ x h))⟩

/-! ### Opposite third corners -/

theorem orient_comb (P Q R : Point Rat) (α β γ : Rat) (hs : α+β+γ=1) :
    orient P Q (combination (⟨P, Q, R⟩ : Triangle Rat) α β γ)=γ*orient P Q R := by
  show (Q.1-P.1)*((α*P.2+β*Q.2+γ*R.2)-P.2)-(Q.2-P.2)*((α*P.1+β*Q.1+γ*R.1)-P.1)=
    γ*((Q.1-P.1)*(R.2-P.2)-(Q.2-P.2)*(R.1-P.1))
  have hα : α=1-β-γ := by grind
  subst hα
  grind

theorem segment_of_opposite (P Q R R' x : Point Rat) (hop : Opposite P Q R R')
    (h1 : Closed (⟨P, Q, R⟩ : Triangle Rat) x) (h2 : Closed (⟨P, Q, R'⟩ : Triangle Rat) x) :
    ∃ α β : Rat, 0≤α ∧ 0≤β ∧ α+β=1 ∧ x=(α*P.1+β*Q.1, α*P.2+β*Q.2) := by
  obtain ⟨α, β, γ, ha, hb, hc, hs, hx⟩ := h1
  obtain ⟨α', β', γ', _, _, hc', hs', hx'⟩ := h2
  have e1 := orient_comb P Q R α β γ hs
  have e2 := orient_comb P Q R' α' β' γ' hs'
  rw [← hx] at e1
  rw [← hx'] at e2
  have hγ : γ=0 := by
    rcases hop with ⟨o1, o2⟩|⟨o1, o2⟩
    · have m2 := Rat.mul_nonneg hc' (show 0 ≤ -orient P Q R' by grind)
      have hz : γ*orient P Q R≤0 := by grind
      rcases FanOrder.tri γ 0 with g|g|g
      · grind
      · exact g
      · have := Rat.mul_pos g o1; grind
    · have m2 := Rat.mul_nonneg hc' (Rat.le_of_lt o2)
      have hz : 0≤γ*orient P Q R := by grind
      rcases FanOrder.tri γ 0 with g|g|g
      · grind
      · exact g
      · have := Rat.mul_pos g (show 0 < -orient P Q R by grind); grind
  subst hγ
  refine ⟨α, β, ha, hb, by grind, ?_⟩
  rw [hx]; show (_, _)=(_, _); ext <;> simp only <;> grind

/-! ### Hinge contact -/

theorem inHull_of_segment (s : Triangle Rat) (a b : Fin 3) (hab : a≠b) (g : Fin 3 → Bool)
    (hg : ∀ k, g k=true ↔ (k=a ∨ k=b)) (α β : Rat) (ha : 0≤α) (hb : 0≤β) (hs : α+β=1)
    (x : Point Rat) (hx : x=(α*(corner s a).1+β*(corner s b).1, α*(corner s a).2+β*(corner s b).2)) :
    InHull s g x := by
  have hga : g a=true := (hg a).mpr (Or.inl rfl)
  have hgb : g b=true := (hg b).mpr (Or.inr rfl)
  have hz := Rat.le_refl (a:=0)
  have c0 : corner s 0=s.a := rfl
  have c1 : corner s 1=s.b := rfl
  have c2 : corner s 2=s.c := rfl
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl
  all_goals first | exact absurd rfl hab | skip
  all_goals simp only [c0, c1, c2] at hx
  · have g2 : g 2=false := by cases h : g 2; rfl; have := (hg 2).mp h; simp at this
    refine ⟨α, β, 0, ha, hb, hz, by grind, ?_, ?_⟩
    · rw [hx]; show (_, _)=(_, _); ext <;> simp only <;> grind
    · intro k hk; rcases fin3_cases k with rfl|rfl|rfl
      · rw [hga] at hk; cases hk
      · rw [hgb] at hk; cases hk
      · rfl
  · have g1 : g 1=false := by cases h : g 1; rfl; have := (hg 1).mp h; simp at this
    refine ⟨α, 0, β, ha, hz, hb, by grind, ?_, ?_⟩
    · rw [hx]; show (_, _)=(_, _); ext <;> simp only <;> grind
    · intro k hk; rcases fin3_cases k with rfl|rfl|rfl
      · rw [hga] at hk; cases hk
      · rfl
      · rw [hgb] at hk; cases hk
  · have g2 : g 2=false := by cases h : g 2; rfl; have := (hg 2).mp h; simp at this
    refine ⟨β, α, 0, hb, ha, hz, by grind, ?_, ?_⟩
    · rw [hx]; show (_, _)=(_, _); ext <;> simp only <;> grind
    · intro k hk; rcases fin3_cases k with rfl|rfl|rfl
      · rw [hgb] at hk; cases hk
      · rw [hga] at hk; cases hk
      · rfl
  · have g0 : g 0=false := by cases h : g 0; rfl; have := (hg 0).mp h; simp at this
    refine ⟨0, α, β, hz, ha, hb, by grind, ?_, ?_⟩
    · rw [hx]; show (_, _)=(_, _); ext <;> simp only <;> grind
    · intro k hk; rcases fin3_cases k with rfl|rfl|rfl
      · rfl
      · rw [hga] at hk; cases hk
      · rw [hgb] at hk; cases hk
  · have g1 : g 1=false := by cases h : g 1; rfl; have := (hg 1).mp h; simp at this
    refine ⟨β, 0, α, hb, hz, ha, by grind, ?_, ?_⟩
    · rw [hx]; show (_, _)=(_, _); ext <;> simp only <;> grind
    · intro k hk; rcases fin3_cases k with rfl|rfl|rfl
      · rw [hgb] at hk; cases hk
      · rfl
      · rw [hga] at hk; cases hk
  · have g0 : g 0=false := by cases h : g 0; rfl; have := (hg 0).mp h; simp at this
    refine ⟨0, β, α, hz, hb, ha, by grind, ?_, ?_⟩
    · rw [hx]; show (_, _)=(_, _); ext <;> simp only <;> grind
    · intro k hk; rcases fin3_cases k with rfl|rfl|rfl
      · rfl
      · rw [hgb] at hk; cases hk
      · rw [hga] at hk; cases hk

theorem interiorsDisjoint_eta (s t : Triangle Rat) :
    InteriorsDisjoint (⟨s.a, s.b, s.c⟩ : Triangle Rat) ⟨t.a, t.b, t.c⟩ ↔ InteriorsDisjoint s t := by
  cases s; cases t; exact Iff.rfl

/-- **Two disjoint nondegenerate triangles on a shared edge touch only along that edge.** -/
theorem hinge_contactGlued (s t : Triangle Rat) (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (hac : corner s a=corner t c) (hbd : corner s b=corner t d)
    (hns : Nondegenerate s) (hnt : Nondegenerate t) (hdis : InteriorsDisjoint s t)
    (g : Fin 3 → Bool) (hg : ∀ k, g k=true ↔ (k=a ∨ k=b)) : ContactGlued s t g := by
  intro x hs ht
  have nvs := hingeView_nondegenerate s a b hab hns
  have nvt := hingeView_nondegenerate t c d hcd hnt
  have dv : InteriorsDisjoint (hingeView s a b) (hingeView t c d) := by
    intro p ⟨h1, h2⟩
    exact hdis p ⟨(hingeView_interior s a b hab p).mp h1, (hingeView_interior t c d hcd p).mp h2⟩
  have hvs : hingeView s a b=⟨corner s a, corner s b, corner s (remaining a b)⟩ := rfl
  have hvt : hingeView t c d=⟨corner s a, corner s b, corner t (remaining c d)⟩ := by
    show (⟨corner t c, corner t d, corner t (remaining c d)⟩ : Triangle Rat)=_
    rw [hac, hbd]
  rw [hvs] at nvs dv
  rw [hvt] at nvt dv
  have hop := disjoint_shared_edge_opposite _ _ _ _ nvs nvt dv
  have cs := (closed_hingeView s a b hab x).mpr hs
  have ct := (closed_hingeView t c d hcd x).mpr ht
  rw [hvs] at cs
  rw [hvt] at ct
  obtain ⟨α, β, ha, hb, hsum, hx⟩ := segment_of_opposite _ _ _ _ x hop cs ct
  exact inHull_of_segment s a b hab g hg α β ha hb hsum x hx

/-! ### Mesh level -/

/-- A developed face of a valid mesh is nondegenerate. -/
theorem develop_nondegenerate (m : Mesh) (hm : MeshValid m) (q : Triangle Rat) (f : Nat)
    (hf : f<m.faces.length) (hd : Develops q (faceAt m f).triangle) : Nondegenerate q := by
  obtain ⟨hpos, hcert⟩ := hm.2.1 f hf
  exact metric_nondegenerate q _ (spatialData_valid _ _ hcert)
    (fun h => by
      have h' : (faceAt m f).area=0 := h
      rw [h'] at hpos; exact Rat.lt_irrefl hpos)
    (develops_realizes q _ _ hd)

theorem fin3_ne (a b : Fin 3) (h : a≠b) : a.val≠b.val := fun e => h (Fin.ext e)

/-- **Hinge pairs, first orientation.** -/
theorem hinge_pair_contact0 (m : Mesh) (mask : List Bool) (hm : MeshValid m) (htw : NoTwinFaces m)
    (q : Nat → Triangle Rat) (hg : MaskGlued m mask q)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hpd : PairwiseDisjoint m.faces.length q) (ei : Nat) (he : ei<m.edges.length)
    (hmask : mask.getD ei false=true) :
    ContactGlued (q (edgeAt m ei).face0) (q (edgeAt m ei).face1)
      (fun c => meshGlueB m mask (edgeAt m ei).face0 (edgeAt m ei).face1 c.val) := by
  obtain ⟨hf0, hf1, hne, hlr, hlr1, _, _⟩ := hm.2.2 ei he
  obtain ⟨g1, g2⟩ := hg ei he hmask
  exact hinge_contactGlued _ _ _ _ _ _ hlr hlr1 g1 g2
    (develop_nondegenerate m hm _ _ hf0 (hd _ hf0)) (develop_nondegenerate m hm _ _ hf1 (hd _ hf1))
    (hpd _ _ hf0 hf1 hne) _ (fun k => glue_hinge0 m mask hm htw ei he hmask k)

/-- **Hinge pairs, second orientation.** -/
theorem hinge_pair_contact1 (m : Mesh) (mask : List Bool) (hm : MeshValid m) (htw : NoTwinFaces m)
    (q : Nat → Triangle Rat) (hg : MaskGlued m mask q)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hpd : PairwiseDisjoint m.faces.length q) (ei : Nat) (he : ei<m.edges.length)
    (hmask : mask.getD ei false=true) :
    ContactGlued (q (edgeAt m ei).face1) (q (edgeAt m ei).face0)
      (fun c => meshGlueB m mask (edgeAt m ei).face1 (edgeAt m ei).face0 c.val) := by
  obtain ⟨hf0, hf1, hne, hlr, hlr1, _, _⟩ := hm.2.2 ei he
  obtain ⟨g1, g2⟩ := hg ei he hmask
  exact hinge_contactGlued _ _ _ _ _ _ hlr1 hlr g1.symm g2.symm
    (develop_nondegenerate m hm _ _ hf1 (hd _ hf1)) (develop_nondegenerate m hm _ _ hf0 (hd _ hf0))
    (hpd _ _ hf1 hf0 (fun h => hne h.symm)) _ (fun k => glue_hinge1 m mask hm htw ei he hmask k)

/-- Hinge pairs in any order. -/
theorem hinge_contact (m : Mesh) (mask : List Bool) (hm : MeshValid m) (htw : NoTwinFaces m)
    (q : Nat → Triangle Rat) (hg : MaskGlued m mask q)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hpd : PairwiseDisjoint m.faces.length q) (f g : Nat)
    (hh : ∃ ei, ei<m.edges.length ∧ mask.getD ei false=true ∧
      (((edgeAt m ei).face0=f ∧ (edgeAt m ei).face1=g) ∨ ((edgeAt m ei).face0=g ∧ (edgeAt m ei).face1=f))) :
    ContactGlued (q f) (q g) (fun c => meshGlueB m mask f g c.val) := by
  obtain ⟨ei, he, hmask, ⟨h1, h2⟩|⟨h1, h2⟩⟩ := hh
  · subst h1 h2; exact hinge_pair_contact0 m mask hm htw q hg hd hpd ei he hmask
  · subst h1 h2; exact hinge_pair_contact1 m mask hm htw q hg hd hpd ei he hmask

/-- **Hinge pairs of the constructed body.** -/
theorem body_hinge_contact (H : Interface.W → Nat) (hV : Interface.TheoremVSpec (Con.bodyData H))
    (x : Interface.W) (src : BinarySource.Source) (hp : BinarySource.parse x=some src)
    (mask : List Bool) (q : Nat → Triangle Rat)
    (hg : MaskGlued (Interface.meshOf (Con.bodyData H x)) mask q)
    (hd : ∀ f, f<(Interface.meshOf (Con.bodyData H x)).faces.length →
      Develops (q f) (faceAt (Interface.meshOf (Con.bodyData H x)) f).triangle)
    (hpd : PairwiseDisjoint (Interface.meshOf (Con.bodyData H x)).faces.length q) (f g : Nat)
    (hh : ∃ ei, ei<(Interface.meshOf (Con.bodyData H x)).edges.length ∧ mask.getD ei false=true ∧
      (((edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face0=f ∧ (edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face1=g) ∨
       ((edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face0=g ∧ (edgeAt (Interface.meshOf (Con.bodyData H x)) ei).face1=f))) :
    ContactGlued (q f) (q g) (fun c => meshGlueB (Interface.meshOf (Con.bodyData H x)) mask f g c.val) :=
  hinge_contact _ mask (BodyFacets.body_valid H hV x src hp) (BodyFacets.body_noTwin H hV x src hp)
    q hg hd hpd f g hh

end ConvexUnfolding.SectionI.Strong.HingeContact
