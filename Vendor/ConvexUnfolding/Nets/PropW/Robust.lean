module

public import ConvexUnfolding.Nets.PropW.Separation
public import ConvexUnfolding.Nets.PropW.Expansion

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item G1: uniform (hierarchical) separations and their robustness

The generic lemmas behind the uniform reference-level argument of the design notes /
the design notes §7 (no per-pair table for the 1,525,000+ non-touching pairs). For a pair of
faces the separator is taken at the highest level of the hierarchy piece / coarse cell / template
face where they differ, and is made robust by a shift or a rotation; robust separators survive any
perturbation of the corners that is small compared with the margin.

Proved (over `ℚ`):

* `side_sub_le`: `|side E o p' − side E o p| ≤ n1 E · n1 (p' − p)` (fixed line, moved point);
* `robust_perturb`: corners `≤ −m` / `≥ m` on a line, corners moved by `n1 ≤ δ` with
  `n1 E · δ < m` ⇒ strictly `< 0` / `> 0` (the perturbation step: no first-order term needed for a
  separator that is fixed in the normalised frame);
* `side_of_closed`: a point of a closed triangle whose corners satisfy `side ≤ c` satisfies `side ≤ c`
  (cell containment: a face inside a coarse cell inherits the coarse separator);
* `side_affine`: for an affine map `p ↦ M p + b` (`M` given by its columns), the separator
  transports: `side (M E) (A o) (A p) = det M · side E o p` (template table → every guard cell);
* `shift_side`, `shift_margin`: shifting the line along `J E` by `s` subtracts `s · |E|²`: a weak
  separation with margin `m` on one side becomes a two-sided margin `m/2`;
* `rotate_side`, `rotate_margin`: rotating to `E − εJE` adds `ε · dot(E, p − o)`: corners ON the
  line acquire the sign of their position along the line, corners off the line keep a margin; this
  resolves the "both faces meet the separator at different points" pairs (6,168 in assembly A).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

theorem side_sub_le (E o p p' : Point Rat) :
    (side E o p'-side E o p).abs ≤ n1 E*n1 (sub p' p) := by
  have e : side E o p'-side E o p=det E (sub p' p) := by unfold side det sub; grind
  rw [e]; exact det_abs_le E (sub p' p)

/-- **Robust separators survive perturbations.** -/
theorem robust_perturb (E o p p' : Point Rat) (m δ : Rat) (hδ : n1 (sub p' p) ≤ δ) (hsmall : n1 E*δ<m) :
    (side E o p ≤ -m → side E o p'<0) ∧ (m ≤ side E o p → 0<side E o p') := by
  have h1 := side_sub_le E o p p'
  have h2 := Rat.mul_le_mul_of_nonneg_left hδ (n1_nonneg E)
  have h3 := le_abs (side E o p'-side E o p)
  have h4 := neg_abs_le (side E o p'-side E o p)
  constructor <;> intro h <;> grind

/-- A point of a closed triangle lies on the same side as its corners. -/
theorem side_of_closed (E o : Point Rat) (t : Triangle Rat) (c : Rat)
    (ha : side E o t.a ≤ c) (hb : side E o t.b ≤ c) (hc : side E o t.c ≤ c) (p : Point Rat)
    (hp : Closed t p) : side E o p ≤ c := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := hp
  rw [side_combination E o t α β γ hs]
  have h1 := Rat.mul_le_mul_of_nonneg_left ha hα
  have h2 := Rat.mul_le_mul_of_nonneg_left hb hβ
  have h3 := Rat.mul_le_mul_of_nonneg_left hc hγ
  have h4 : α*c+β*c+γ*c=c := by rw [← Rat.add_mul, ← Rat.add_mul, hs, Rat.one_mul]
  grind

/-- The affine map `p ↦ p.1·u + p.2·v + b`. -/
def aff (u v b : Point Rat) (p : Point Rat) : Point Rat :=
  (p.1*u.1+p.2*v.1+b.1, p.1*u.2+p.2*v.2+b.2)

/-- Its linear part. -/
def lin (u v : Point Rat) (p : Point Rat) : Point Rat := (p.1*u.1+p.2*v.1, p.1*u.2+p.2*v.2)

/-- **Affine transport of a separator** (template → guard cell). -/
theorem side_affine (u v b E o p : Point Rat) :
    side (lin u v E) (aff u v b o) (aff u v b p)=det u v*side E o p := by
  unfold side lin aff det sub; grind

/-- Shift the base point along `J E` by `s`. -/
def shiftPt (E o : Point Rat) (s : Rat) : Point Rat := (o.1-s*E.2, o.2+s*E.1)

theorem shift_side (E o p : Point Rat) (s : Rat) :
    side E (shiftPt E o s) p=side E o p-s*sq E := by
  unfold side shiftPt det sub sq dot; grind

/-- A one-sided margin becomes a two-sided margin after the shift `s = m/(2|E|²)`. -/
theorem shift_margin (E o p q : Point Rat) (m : Rat) (hE : 0<sq E)
    (hp : side E o p ≤ 0) (hq : m ≤ side E o q) :
    side E (shiftPt E o (m/(2*sq E))) p ≤ -(m/2) ∧ m/2 ≤ side E (shiftPt E o (m/(2*sq E))) q := by
  rw [shift_side, shift_side]
  have e : m/(2*sq E)*sq E=m/2 := by
    have hne : sq E≠0 := by grind
    rw [Rat.div_def, Rat.div_def]
    have : m*(2*sq E)⁻¹*sq E=m*((2*sq E)⁻¹*(2*sq E))*(1/2) := by
      rw [Rat.div_def, Rat.one_mul]; grind
    rw [this, Rat.inv_mul_cancel _ (by grind)]; grind
  rw [e]; constructor <;> grind

/-- The rotated direction `E − ε J E`. -/
def rotDir (E : Point Rat) (ε : Rat) : Point Rat := (E.1+ε*E.2, E.2-ε*E.1)

theorem rotate_side (E o p : Point Rat) (ε : Rat) :
    side (rotDir E ε) o p=side E o p+ε*dot E (sub p o) := by
  unfold side rotDir det dot sub; grind

/-- **Rotation margin.** Corners off the line with margin `c` keep margin `c − ε·n1 E·R`;
corners on the line at position `≤ −d` along the line get margin `ε d`. -/
theorem rotate_margin (E o p : Point Rat) (ε c d R : Rat) (hε : 0 ≤ ε)
    (hR : n1 (sub p o) ≤ R) :
    (side E o p ≤ -c → side (rotDir E ε) o p ≤ -c+ε*(n1 E*R)) ∧
    (side E o p=0 → dot E (sub p o) ≤ -d → side (rotDir E ε) o p ≤ -(ε*d)) := by
  rw [rotate_side]
  have hd : (dot E (sub p o)).abs ≤ n1 E*n1 (sub p o) := by
    have e : dot E (sub p o)=det (E.2,-E.1) (sub p o) := by unfold dot det; grind
    rw [e]
    have := det_abs_le (E.2,-E.1) (sub p o)
    have hn : n1 (E.2,-E.1)=n1 E := by
      unfold n1; simp only []; rw [abs_neg']; grind
    rw [hn] at this; exact this
  have hRR := Rat.mul_le_mul_of_nonneg_left hR (n1_nonneg E)
  have hle := le_abs (dot E (sub p o))
  have h1 := Rat.mul_le_mul_of_nonneg_left (show dot E (sub p o) ≤ n1 E*R by grind) hε
  constructor
  · intro h; grind
  · intro h0 hneg
    have := Rat.mul_le_mul_of_nonneg_left hneg hε
    grind

end ConvexUnfolding.SectionI.PropW
