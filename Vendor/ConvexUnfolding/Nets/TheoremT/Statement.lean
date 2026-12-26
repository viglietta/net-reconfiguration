module

public import ConvexUnfolding.Development.MaskAdapterCorrectness
public import ConvexUnfolding.Nets.PropW.Development

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T (FHT §4): statement-level definitions

Module `ConvexUnfolding.Nets.TheoremT.Statement`, namespace `ConvexUnfolding.SectionI.TheoremT`.

Definitions only (plus definitional unfolding lemmas); see the design notes.

* `HingeOpposite`, `Unfolding`: an unfolding of a `DeterministicTreeChecker` input in the sense of
  FHT §1.2 (glued along the designated hinges, every face congruent to its spatial face, every child on
  the side of the hinge opposite to its parent's third corner);
* `MaskOpposite`, `MaskUnfolding`: the same in the original face numbering of a labeled mask
  (`MaskAdapter`);
* `OverlapWitness`: two distinct faces with a common positive-barycentric interior point;
* `carry`, `cornerTri`, `Dval`, `D1val`: carried points and the determinants `D`, `D0`, `D1` of FHT §4.1,
  affine maps being given by their values at the three layout corners;
* `J`, `dilate`, `FieldGlued`, `FieldStrain`, `FirstOrderField`: first-order fields of the tree itself
  (FHT §4.1, AMB §1.6), the strain `M_f = g_f g_fᵀ/2` being expressed edgewise, `2 e·ΔU = (ΔH)²`, with
  an optional global dilation coefficient `κ` (`κ = 0` is FHT's notion).

Nothing is proved about the constructor here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.MaskAdapter
  ConvexUnfolding.SectionI.PropW

/-! ### Unfoldings and overlap witnesses -/

section Field
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Every designated hinge puts the child strictly on the side opposite to the parent's third corner. -/
def HingeOpposite (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (q : Nat → Triangle K) : Prop :=
  ∀ i, 0<i → i<F →
    Opposite (q i).a (q i).b (corner (q (parent i)) (remaining (left i) (right i))) (q i).c

/-- An unfolding (FHT §1.2) of a checker input. -/
def Unfolding (input : DeterministicTreeChecker.Input) (q : Nat → Triangle K) : Prop :=
  TreeGlued input.length (DeterministicTreeChecker.parent input) (DeterministicTreeChecker.left input)
      (DeterministicTreeChecker.right input) q ∧
    (∀ i, i<input.length → Develops (q i) (DeterministicTreeChecker.face input i)) ∧
    HingeOpposite input.length (DeterministicTreeChecker.parent input) (DeterministicTreeChecker.left input)
      (DeterministicTreeChecker.right input) q

/-- Two distinct faces with a common interior point. -/
def OverlapWitness (F : Nat) (q : Nat → Triangle K) : Prop :=
  ∃ i j : Nat, ∃ p : Point K, i<F ∧ j<F ∧ i≠j ∧ Interior (q i) p ∧ Interior (q j) p

/-- Every retained labeled edge separates the third corners of its two faces. -/
def MaskOpposite (m : Mesh) (mask : List Bool) (q : Nat → Triangle K) : Prop :=
  ∀ ei, ei<m.edges.length → mask.getD ei false=true →
    Opposite (corner (q (edgeAt m ei).face0) (edgeAt m ei).left0)
      (corner (q (edgeAt m ei).face0) (edgeAt m ei).right0)
      (corner (q (edgeAt m ei).face0) (remaining (edgeAt m ei).left0 (edgeAt m ei).right0))
      (corner (q (edgeAt m ei).face1) (remaining (edgeAt m ei).left1 (edgeAt m ei).right1))

/-- An unfolding of the retained labeled edges of a mask, in the original face numbering. -/
def MaskUnfolding (m : Mesh) (mask : List Bool) (q : Nat → Triangle K) : Prop :=
  MaskGlued m mask q ∧ (∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle) ∧
    MaskOpposite m mask q

end Field

/-! ### Carried points, determinants, first-order fields (over `ℚ`) -/

/-- The point with barycentric coordinates `w` in `t`. -/
def carry (t : Triangle Rat) (w : Rat × Rat × Rat) : Point Rat := combination t w.1 w.2.1 w.2.2

/-- Barycentric coordinates sum to one. -/
def Bary (w : Rat × Rat × Rat) : Prop := w.1+w.2.1+w.2.2=1

/-- `ℓ¹` mass of barycentric coordinates. -/
def bmass (w : Rat × Rat × Rat) : Rat := w.1.abs+w.2.1.abs+w.2.2.abs

/-- The triangle of corner values of a corner-value field. -/
def cornerTri (V : Nat → Fin 3 → Point Rat) (i : Nat) : Triangle Rat := ⟨V i 0, V i 1, V i 2⟩

/-- `D(X) = det(X_f(b) − X_f(a), X_g(c) − X_f(a))` for carried points `a, b` of `f`, `c` of `g`. -/
def Dval (X : Nat → Triangle Rat) (f g : Nat) (wa wb wc : Rat × Rat × Rat) : Rat :=
  det (sub (carry (X f) wb) (carry (X f) wa)) (sub (carry (X g) wc) (carry (X f) wa))

/-- `D1 = det(U_f(b) − U_f(a), c − a) + det(b − a, U_g(c) − U_f(a))` (FHT §4.1). -/
def D1val (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat)
    (wa wb wc : Rat × Rat × Rat) : Rat :=
  det (sub (carry (cornerTri V f) wb) (carry (cornerTri V f) wa))
      (sub (carry (Lay g) wc) (carry (Lay f) wa)) +
    det (sub (carry (Lay f) wb) (carry (Lay f) wa))
      (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa))

/-- Rotation by a right angle, `J(x,y) = (−y,x)`. -/
def J (p : Point Rat) : Point Rat := (-p.2, p.1)

/-- Add the dilation `p ↦ (κ/2) p` to a corner-value field. -/
def dilate (κ : Rat) (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) : Nat → Fin 3 → Point Rat :=
  fun i k => add (V i k) (smul (κ/2) (corner (Lay i) k))

/-- Values at hinge corners agree (the field is continuous across every designated hinge). -/
def FieldGlued (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (V : Nat → Fin 3 → Point Rat) : Prop :=
  ∀ i, 0<i → i<F → V i 0=V (parent i) (left i) ∧ V i 1=V (parent i) (right i)

/-- Edgewise strain: `2 e·ΔV + κ |e|² = (ΔH)²` on every edge of every face. -/
def FieldStrain (F : Nat) (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (κ : Rat)
    (V : Nat → Fin 3 → Point Rat) : Prop :=
  ∀ i, i<F → ∀ k l : Fin 3,
    2*dot (sub (corner (Lay i) l) (corner (Lay i) k)) (sub (V i l) (V i k)) +
        κ*sq (sub (corner (Lay i) l) (corner (Lay i) k)) =
      (Hgt i l-Hgt i k)*(Hgt i l-Hgt i k)

/-- A first-order field of the tree itself (FHT §4.1 with `M_f = g_f g_fᵀ/2`). -/
def FirstOrderField (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (V : Nat → Fin 3 → Point Rat) : Prop :=
  FieldGlued F parent left right V ∧ FieldStrain F Lay Hgt 0 V

theorem carry_eq (t : Triangle Rat) (w : Rat × Rat × Rat) :
    carry t w=combination t w.1 w.2.1 w.2.2 := rfl

end ConvexUnfolding.SectionI.TheoremT
