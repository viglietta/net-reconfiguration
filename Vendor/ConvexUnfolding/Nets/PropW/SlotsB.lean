module

public import ConvexUnfolding.Nets.PropW.FieldRunFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G2: kernel checks of the rows of assembly B

Module `ConvexUnfolding.Nets.PropW.SlotsB`. Kernel checks (`decide +kernel`): the 49 tree steps of
assembly B are well formed (`stepsB_ok`), and in each of the eleven slots the 393 pure rows pass their slot
test (`slotsB_ok`). Consequence `rowsB_lower`: at every parameter point `θ`, every certified row of B, evaluated
on the field at the heights `hgt θ`, is at least `μ·θ₃²` (`μ = 2^-1997`).
-/

@[expose] public section

noncomputable section

namespace ConvexUnfolding.SectionI.PropW.Rows

open ConvexUnfolding.SectionI.PropW

theorem stepsB_ok : stepsOK fcB stepsB = true := by decide +kernel

theorem slotB0 : slotOK fcB stepsB rpB [] [] 0 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB1 : slotOK fcB stepsB rpB [] [] 1 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB2 : slotOK fcB stepsB rpB [] [] 2 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB3 : slotOK fcB stepsB rpB [] [] 3 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB4 : slotOK fcB stepsB rpB [] [] 4 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB5 : slotOK fcB stepsB rpB [] [] 5 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB6 : slotOK fcB stepsB rpB [] [] 6 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB7 : slotOK fcB stepsB rpB [] [] 7 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB8 : slotOK fcB stepsB rpB [] [] 8 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB9 : slotOK fcB stepsB rpB [] [] 9 = true := by rw [← slotOKT_eq]; decide +kernel
theorem slotB10 : slotOK fcB stepsB rpB [] [] 10 = true := by rw [← slotOKT_eq]; decide +kernel

theorem slotsB_ok : ∀ σ, σ < 11 → slotOK fcB stepsB rpB [] [] σ = true
  | 0, _ => slotB0 | 1, _ => slotB1 | 2, _ => slotB2 | 3, _ => slotB3 | 4, _ => slotB4 | 5, _ => slotB5
  | 6, _ => slotB6 | 7, _ => slotB7 | 8, _ => slotB8 | 9, _ => slotB9 | 10, _ => slotB10
  | _+11, h => absurd h (by omega)

/-- **Assembly B**: every certified (pure) row is at least `μ θ₃²` at the heights `hgt θ`. -/
theorem rowsB_lower (θ : Nat → Rat) : ∀ ch ∈ rpB, ∀ c ∈ ch, muC*(θ 3*θ 3) ≤ rowC fcB (fieldAt fcB stepsB (hgt θ)) c := by
  intro ch hch c hc
  have h := row_lower fcB stepsB stepsB_ok c loPure (fun σ hσ =>
    (slotOK_sound fcB stepsB rpB [] [] σ (slotsB_ok σ hσ)).1 ch hch c hc) θ
  have e : loPure 0+θ 0*θ 0*loPure 6+θ 1*θ 1*loPure 7+θ 2*θ 2*loPure 8+θ 3*θ 3*loPure 9+θ 4*θ 4*loPure 10
      = muC*(θ 3*θ 3) := by
    have e0 : loPure 0 = 0 := rfl
    have e6 : loPure 6 = 0 := rfl
    have e7 : loPure 7 = 0 := rfl
    have e8 : loPure 8 = 0 := rfl
    have e9 : loPure 9 = muC := rfl
    have e10 : loPure 10 = 0 := rfl
    rw [e0, e6, e7, e8, e9, e10]; grind
  rw [e] at h; exact h

end ConvexUnfolding.SectionI.PropW.Rows
