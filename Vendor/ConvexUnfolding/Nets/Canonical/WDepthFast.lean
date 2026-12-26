module

public import ConvexUnfolding.Nets.Canonical.WDepthBudget

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Point bounds of the W layouts as natural-number comparisons

`powerF k` is `power k = (2:Rat)^k` written as the cast of `Nat.pow 2 k`. `pointBound_eq`
turns the rational point bound `n1 (toQ p) ≤ power k` into a comparison of natural numbers,
which the kernel evaluates much faster than the rational absolute values and sum.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

/-- `power k` as the cast of a natural-number power. -/
def powerF (k : Nat) : Rat := ((Nat.pow 2 k : Nat) : Rat)

theorem powerF_eq : powerF = power := by
  funext k
  unfold powerF power
  rw [show Nat.pow 2 k = 2 ^ k from rfl, Rat.natCast_pow]
  rfl

theorem abs_intCast_eq (x : Int) : ((x : Rat)).abs = ((x.natAbs : Nat) : Rat) := by
  rcases Int.le_total 0 x with h | h
  · rw [Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr h), ← Rat.intCast_natCast, Int.natAbs_of_nonneg h]
  · rw [Rat.abs_of_nonpos (Rat.intCast_nonpos.mpr h), ← Rat.intCast_natCast,
      Int.ofNat_natAbs_of_nonpos h, Rat.intCast_neg]

/-- The point bound `n1 (toQ p) ≤ power k` as a comparison of natural numbers. -/
theorem pointBound_eq (k : Nat) (p : IPt) :
    decide (n1 (toQ p)≤power k) = decide (p.1.natAbs + p.2.natAbs ≤ Nat.pow 2 k) := by
  apply decide_eq_decide.mpr
  unfold n1 toQ
  rw [abs_intCast_eq, abs_intCast_eq, ← Rat.natCast_add, ← powerF_eq]
  unfold powerF
  exact Rat.natCast_le_natCast

end

end ConvexUnfolding.SectionJ.Canonical
