module

public import ConvexUnfolding.Development.RationalDevelopmentCertificate

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, step (iii): separating lines give interior disjointness

Module `ConvexUnfolding.Nets.PropW.Separation`, namespace `ConvexUnfolding.SectionI.PropW`.

This is the exact geometric core of the last two paragraphs of the proof of Lemma 12 of
the design notes
("all nine comparisons nonnegative along one developed edge line ⇒ interiors disjoint"), stated
for an arbitrary ordered field `K` in the inherited triangle semantics
(`TriangleSemantics.Interior`, `InteriorsDisjoint`, `RationalTreeDevelopment.PairwiseDisjoint`).

Proved:

* `side E o p := det E (p - o)` (the comparison `det(E, y - x)` of the prose with `x = o`);
  `side_combination` (affine in barycentric coordinates);
* `det_zero_of_parallel`: two vectors both parallel to a nonzero `E` have zero determinant;
* `interior_side_neg`: if a nondegenerate triangle has all three corners in the closed half-plane
  `side E o ≤ 0`, `E ≠ 0`, then every interior point is in the open half-plane `side E o < 0`;
* **`separated_disjoint`**: weak separation by one line (`≤ 0` on the corners of `s`, `≥ 0` on the
  corners of `t`, `E ≠ 0`, both triangles nondegenerate) implies `InteriorsDisjoint s t`; boundary
  contact (shared vertices, shared edges, the prose's "identified corners") is allowed;
* `pairwise_of_map`: `PairwiseDisjoint` of the image of a layout under any combination-preserving
  map (`AffineNormalization.PreservesCombinations`, injectivity NOT required) implies
  `PairwiseDisjoint` of the layout itself;
* `simil`, `simil_preserves`: the maps `p ↦ d + w·(p - c)` (complex multiplication `w·u` =
  `PlaneRigidity.hinge u w.1 w.2`) preserve combinations, so a layout may be renormalised by any
  such similarity (in particular by the one that puts the root edge on its footprint) before the
  separation certificates are checked.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate

section Field

variable {K : Type u} [Field K]

/-- The comparison `det(E, p - o)`. -/
def side (E o p : Point K) : K := det E (sub p o)

theorem side_combination (E o : Point K) (t : Triangle K) (α β γ : K) (hs : α+β+γ=1) :
    side E o (combination t α β γ)=α*side E o t.a+β*side E o t.b+γ*side E o t.c := by
  have hg : γ=1-α-β := by grind
  subst hg
  unfold side det sub combination
  grind

theorem det_zero_of_parallel (E u v : Point K) (hE : E≠(0,0)) (hu : det E u=0) (hv : det E v=0) :
    det u v=0 := by
  unfold det at *
  by_cases h1 : E.1=0
  · have h2 : E.2≠0 := by
      intro h2; apply hE; exact Prod.ext h1 h2
    have hm : E.2*(u.1*v.2-u.2*v.1)=0 := by grind
    rcases Field.of_mul_eq_zero hm with h | h
    · exact absurd h h2
    · exact h
  · have hm : E.1*(u.1*v.2-u.2*v.1)=0 := by grind
    rcases Field.of_mul_eq_zero hm with h | h
    · exact absurd h h1
    · exact h

theorem orient_eq_det (a b c : Point K) : orient a b c=det (sub b a) (sub c a) := by
  unfold orient det sub; grind

theorem side_neg (E o p : Point K) : side (-E.1,-E.2) o p= -side E o p := by
  unfold side det sub; grind

end Field

section Ordered

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem interior_side_neg (E o : Point K) (t : Triangle K) (hE : E≠(0,0)) (hn : Nondegenerate t)
    (ha : side E o t.a≤0) (hb : side E o t.b≤0) (hc : side E o t.c≤0)
    (p : Point K) (hp : Interior t p) : side E o p<0 := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := hp
  rw [side_combination E o t α β γ hs]
  have h1 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt hα) ha
  have h2 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt hβ) hb
  have h3 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt hγ) hc
  by_cases hlt : α*side E o t.a+β*side E o t.b+γ*side E o t.c<0
  · exact hlt
  · exfalso
    have h : α*side E o t.a+β*side E o t.b+γ*side E o t.c=0 := by grind
    have e1 : α*side E o t.a=0 := by grind
    have e2 : β*side E o t.b=0 := by grind
    have e3 : γ*side E o t.c=0 := by grind
    have z1 : side E o t.a=0 := by
      rcases Field.of_mul_eq_zero e1 with h | h
      · exfalso; rw [h] at hα; exact Preorder.lt_irrefl _ hα
      · exact h
    have z2 : side E o t.b=0 := by
      rcases Field.of_mul_eq_zero e2 with h | h
      · exfalso; rw [h] at hβ; exact Preorder.lt_irrefl _ hβ
      · exact h
    have z3 : side E o t.c=0 := by
      rcases Field.of_mul_eq_zero e3 with h | h
      · exfalso; rw [h] at hγ; exact Preorder.lt_irrefl _ hγ
      · exact h
    have du : det E (sub t.b t.a)=0 := by unfold side det sub at *; grind
    have dv : det E (sub t.c t.a)=0 := by unfold side det sub at *; grind
    apply hn
    rw [orient_eq_det]
    exact det_zero_of_parallel E _ _ hE du dv

/-- **Weak separation by one line implies interior disjointness.** -/
theorem separated_disjoint (E o : Point K) (s t : Triangle K) (hE : E≠(0,0))
    (hs : Nondegenerate s) (ht : Nondegenerate t)
    (hsa : side E o s.a≤0) (hsb : side E o s.b≤0) (hsc : side E o s.c≤0)
    (hta : 0≤side E o t.a) (htb : 0≤side E o t.b) (htc : 0≤side E o t.c) :
    InteriorsDisjoint s t := by
  intro p ⟨hps, hpt⟩
  have h1 := interior_side_neg E o s hE hs hsa hsb hsc p hps
  have hE' : ((-E.1,-E.2) : Point K)≠(0,0) := by
    intro h; apply hE
    have h1 : -E.1=0 := congrArg Prod.fst h
    have h2 : -E.2=0 := congrArg Prod.snd h
    exact Prod.ext (by grind) (by grind)
  have h2 := interior_side_neg (-E.1,-E.2) o t hE' ht
    (by rw [side_neg]; grind) (by rw [side_neg]; grind) (by rw [side_neg]; grind) p hpt
  rw [side_neg] at h2
  grind

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Disjointness of an affine image layout implies disjointness of the layout. -/
theorem pairwise_of_map (f : Point K → Point K) (hf : PreservesCombinations f) (F : Nat)
    (q : Nat → Triangle K) (h : PairwiseDisjoint F (fun i => mapTriangle f (q i))) :
    PairwiseDisjoint F q := by
  intro i j hi hj hij p ⟨hpi, hpj⟩
  exact h i j hi hj hij (f p) ⟨(interior_map f hf (q i) _).mpr ⟨p, hpi, rfl⟩,
    (interior_map f hf (q j) _).mpr ⟨p, hpj, rfl⟩⟩

/-- The similarity `p ↦ d + w·(p - c)` (complex multiplication by `w`). -/
def simil (w c d : Point K) (p : Point K) : Point K := add d (hinge (sub p c) w.1 w.2)

theorem simil_preserves (w c d : Point K) : PreservesCombinations (simil w c d) := by
  intro q α β γ hs
  have hg : γ=1-α-β := by grind
  subst hg
  unfold simil add hinge sub combination mapTriangle
  apply Prod.ext <;> simp only [] <;> grind

end Ordered

end ConvexUnfolding.SectionI.PropW
