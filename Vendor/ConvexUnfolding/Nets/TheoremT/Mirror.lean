module

public import ConvexUnfolding.Nets.TheoremT.Overlap
public import ConvexUnfolding.Nets.TheoremT.FirstOrder
public import ConvexUnfolding.Nets.TheoremT.Corners

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: orientation — mirrored developments

Module `ConvexUnfolding.Nets.TheoremT.Mirror`, namespace `ConvexUnfolding.SectionI.TheoremT`.

The candidate's root `spatialRoot` may have the orientation opposite to the flat layout's root; then every
ratio is conjugated. The mirror image `(x, y) ↦ (x, −y)` of an unfolding is again an unfolding, so the
Theorem T statements are applied to the mirrored candidate.

Proved (any ordered field `K` for the unfolding facts, `ℚ` for `Dval` and ratios):

* `orient_mirror`: `orient (m a) (m b) (m c) = −orient a b c`;
* `mirror_preserves`, `mirror_injective`;
* **`mirror_unfolding`**, **`mirror_maskUnfolding`**: mirror images of (mask) unfoldings are (mask) unfoldings;
* `overlap_mirror`: an overlap witness of the mirror image is one of the original (and conversely,
  `overlap_mirror_iff`);
* `Dval_mirror`: `D(mirror X) = −D(X)`; `mirror_ratio`: the ratio of a mirrored triangle is the conjugate;
* `mirror_orient_pos`: if the root is clockwise, the mirrored root is counterclockwise.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
  ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI.PropW

section Field
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Reflection in the first axis. -/
def mirrorPt (p : Point K) : Point K := (p.1, -p.2)

/-- Mirror image of a development. -/
def mirrorDev (q : Nat → Triangle K) (i : Nat) : Triangle K := mapTriangle mirrorPt (q i)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem orient_mirror (a b c : Point K) : orient (mirrorPt a) (mirrorPt b) (mirrorPt c)=-orient a b c := by
  unfold orient mirrorPt; grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem mirror_preserves : PreservesCombinations (mirrorPt (K:=K)) := by
  intro q α β γ _
  unfold mirrorPt combination mapTriangle; apply Prod.ext <;> simp only [] <;> grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem mirror_injective : ∀ x y : Point K, mirrorPt x=mirrorPt y → x=y := by
  intro x y h
  unfold mirrorPt at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [] at h1 h2
  apply Prod.ext
  · exact h1
  · grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem sq_sub_mirror (p q : Point K) : sq (sub (mirrorPt p) (mirrorPt q))=sq (sub p q) := by
  simp only [sq, dot, sub, mirrorPt]; grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem develops_mirror (q : Triangle K) (s : SpatialTriangle) (h : Develops q s) :
    Develops (mapTriangle mirrorPt q) s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show sq (sub (mirrorPt q.b) (mirrorPt q.a))=_; rw [sq_sub_mirror]; exact h1
  · show sq (sub (mirrorPt q.c) (mirrorPt q.a))=_; rw [sq_sub_mirror]; exact h2
  · show sq (sub (mirrorPt q.b) (mirrorPt q.c))=_; rw [sq_sub_mirror]; exact h3

theorem opposite_mirror (a b c d : Point K) (h : Opposite a b c d) :
    Opposite (mirrorPt a) (mirrorPt b) (mirrorPt c) (mirrorPt d) := by
  unfold Opposite at *
  rw [orient_mirror, orient_mirror]
  grind

/-- **The mirror image of an unfolding is an unfolding.** -/
theorem mirror_unfolding (input : DeterministicTreeChecker.Input) (q : Nat → Triangle K)
    (hu : Unfolding input q) : Unfolding input (mirrorDev q) := by
  obtain ⟨ht, hd, ho⟩ := hu
  refine ⟨tree_map _ _ _ _ q mirrorPt ht, fun i hi => develops_mirror _ _ (hd i hi), ?_⟩
  intro i hi0 hi
  have h := opposite_mirror _ _ _ _ (ho i hi0 hi)
  unfold mirrorDev
  rw [corner_map]
  exact h

/-- **The mirror image of a mask unfolding is a mask unfolding.** -/
theorem mirror_maskUnfolding (m : Mesh) (mask : List Bool) (q : Nat → Triangle K)
    (hu : MaskUnfolding m mask q) : MaskUnfolding m mask (mirrorDev q) := by
  obtain ⟨hg, hd, ho⟩ := hu
  refine ⟨?_, fun f hf => develops_mirror _ _ (hd f hf), ?_⟩
  · intro ei he hb
    obtain ⟨h1, h2⟩ := hg ei he hb
    unfold mirrorDev
    simp only [corner_map]
    exact ⟨congrArg mirrorPt h1, congrArg mirrorPt h2⟩
  · intro ei he hb
    have h := opposite_mirror _ _ _ _ (ho ei he hb)
    unfold mirrorDev
    simp only [corner_map]
    exact h

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- An overlap of the mirror image is an overlap of the development. -/
theorem overlap_mirror (F : Nat) (q : Nat → Triangle K) (h : OverlapWitness F (mirrorDev q)) :
    OverlapWitness F q :=
  overlap_of_map F mirrorPt mirror_preserves mirror_injective q h

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem mirror_mirror (q : Nat → Triangle K) : mirrorDev (mirrorDev q)=q := by
  funext i
  unfold mirrorDev mapTriangle mirrorPt
  cases q i with
  | mk a b c =>
    simp only []
    congr 1 <;> apply Prod.ext <;> simp only [] <;> grind

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem overlap_mirror_iff (F : Nat) (q : Nat → Triangle K) :
    OverlapWitness F (mirrorDev q) ↔ OverlapWitness F q := by
  constructor
  · exact overlap_mirror F q
  · intro h
    rw [← mirror_mirror q] at h
    exact overlap_mirror F (mirrorDev q) h

theorem mirror_orient_pos (t : Triangle K) (h : orient t.a t.b t.c<0) :
    0<orient (mapTriangle mirrorPt t).a (mapTriangle mirrorPt t).b (mapTriangle mirrorPt t).c := by
  show 0<orient (mirrorPt t.a) (mirrorPt t.b) (mirrorPt t.c)
  rw [orient_mirror]; grind

end Field

/-! ### Over `ℚ` -/

/-- Complex conjugate. -/
def conjP (z : Point Rat) : Point Rat := (z.1, -z.2)

theorem carry_mirror (t : Triangle Rat) (w : Rat × Rat × Rat) :
    carry (mapTriangle mirrorPt t) w=mirrorPt (carry t w) := by
  unfold carry combination mapTriangle mirrorPt; apply Prod.ext <;> simp only [] <;> grind

theorem Dval_mirror (X : Nat → Triangle Rat) (f g : Nat) (wa wb wc : Rat × Rat × Rat) :
    Dval (mirrorDev X) f g wa wb wc=-Dval X f g wa wb wc := by
  unfold Dval mirrorDev
  rw [carry_mirror, carry_mirror, carry_mirror]
  simp only [det, sub, mirrorPt]; grind

theorem mirror_ratio (t : Triangle Rat) (z : Point Rat) (h : HasRatio t z) :
    HasRatio (mapTriangle mirrorPt t) (conjP z) := by
  unfold HasRatio at *
  show mirrorPt t.c=add (mirrorPt t.a) (cmul (conjP z) (sub (mirrorPt t.b) (mirrorPt t.a)))
  rw [h]
  simp only [mirrorPt, add, cmul, hinge, sub, conjP]; apply Prod.ext <;> simp only [] <;> grind

end ConvexUnfolding.SectionI.TheoremT
