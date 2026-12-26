module

public import ConvexUnfolding.Nets.Canonical.PerturbGeometry

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Geometry bounds with each edge checked once

`geometryCheck q` checks the bounds of the edge vectors `canonicalEdge q i j` for all nine pairs
`(i, j)`. The zero edges `i = j` pass for every face, and `(j, i)` is the negated edge of
`(i, j)`, with the same norm and length. `geometryCheckF` checks the three edges `i < j` only, and
`geometryCheckF_eq` proves it equal to `geometryCheck`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionJ.Registered

def edgeOK (q i j : Nat) : Bool :=
  decide (n1 (canonicalEdge q i j)≤geometryBudget) &&
    decide ((dot2 (canonicalEdge q i j) (canonicalEdge q i j))⁻¹.abs≤geometryBudget)

theorem edgeOK_self (q i : Nat) : edgeOK q i i = true := by
  have h0 : canonicalEdge q i i = (0, 0) := by
    simp only [canonicalEdge, sub2, Rat.sub_self]
  have hb := geometryBudget_one
  have h1 : (0 : Rat) ≤ geometryBudget := Rat.le_trans (by decide) hb
  simp only [edgeOK, h0, n1, dot2, Rat.mul_zero, Rat.add_zero, Rat.inv_zero, Rat.abs_zero,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, h1⟩

theorem edgeOK_symm (q i j : Nat) : edgeOK q j i = edgeOK q i j := by
  have h : canonicalEdge q j i = (-(canonicalEdge q i j).1, -(canonicalEdge q i j).2) := by
    simp only [canonicalEdge, sub2, Rat.neg_sub]
  rw [edgeOK, edgeOK, h]
  simp only [n1, dot2, Rat.abs_neg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  rfl

def geometryCheckF (q : Nat) : Bool :=
  (List.range 3).all (fun k => decide (n1 (canonicalPoint q k)≤geometryBudget)) &&
  (edgeOK q 0 1 && edgeOK q 0 2 && edgeOK q 1 2) &&
  decide ((det2 (canonicalEdge q 0 1) (canonicalEdge q 0 2))⁻¹.abs≤geometryBudget)

theorem geometryCheckF_eq : geometryCheckF = geometryCheck := by
  funext q
  have he : (List.range 3).all (fun i => (List.range 3).all (fun j =>
      decide (n1 (canonicalEdge q i j)≤geometryBudget) &&
      decide ((dot2 (canonicalEdge q i j) (canonicalEdge q i j))⁻¹.abs≤geometryBudget))) =
      (edgeOK q 0 1 && edgeOK q 0 2 && edgeOK q 1 2) := by
    change (List.range 3).all (fun i => (List.range 3).all (fun j => edgeOK q i j)) = _
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.and_true, edgeOK_self, edgeOK_symm q 0 1,
      edgeOK_symm q 0 2, edgeOK_symm q 1 2, Bool.true_and]
    generalize edgeOK q 0 1 = a
    generalize edgeOK q 0 2 = b
    generalize edgeOK q 1 2 = c
    cases a <;> cases b <;> cases c <;> rfl
  unfold geometryCheckF geometryCheck
  rw [he]

end ConvexUnfolding.SectionJ.Canonical.Perturb
