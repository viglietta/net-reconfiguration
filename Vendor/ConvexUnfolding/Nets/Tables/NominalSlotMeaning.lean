module

public import ConvexUnfolding.Nets.Tables.NominalFieldFormula

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact nine-slot formula for the actual canonical nominal vertex values

The literal CanB.valueOf pipeline is bound to canonicalNominalSlot, including
the fixed source phase and subtraction of each root cap value.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem nominal_slots_algebra (w : Nat → Rat) (hw : w 0=1)
    (A B : Nat → Q2) (F : Nat → Rat × Q2) (phi : Rat × Q2) (p : Q2) :
    add2 (sumPoint 9 (fun s => scale2 (w s) (A s)))
      (add2
        (add2 (sumField 9 (fun s => slotScale (w s) (F s))).2
          (sub2 phi.2 (sumPoint 9 (fun s => scale2 (w s) (B s)))))
        (scale2 ((sumField 9 (fun s => slotScale (w s) (F s))).1+phi.1) (J2 p)))=
      sumPoint 9 (fun s => scale2 (w s)
        (if s=0 then
          add2 (sub2 (add2 (A s) (add2 (F s).2 (scale2 (F s).1 (J2 p)))) (B s))
            (add2 phi.2 (scale2 phi.1 (J2 p)))
        else sub2 (add2 (A s) (add2 (F s).2 (scale2 (F s).1 (J2 p)))) (B s))) := by
  apply Prod.ext <;>
    simp [sumPoint,sumField,slotScale,slotAdd,add2,sub2,scale2,hw] <;> grind

theorem triList_getD_labelAt (f : Tri) (k : Fin 3) :
    (triList f).getD k.val 0=Labels.labelAt f k := by
  rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl

/-- Exact nominal vertex coefficients; the remaining premises are finite local checks. -/
theorem canonical_valueOf_slots (F : Nat → Nat → Rat × Q2) (t : Nat → Rat)
    (nu : Rat) (O : Q2)
    (hroot : ∀ c, c<3 → ∀ s, s<9 → F s (canonicalRoot c)=(0,(0,0)))
    (hrec : ∀ f gab,
      gab∈adjOf (selectedHinges 1 e0 (layoutOf footP 1 e0)) f →
      ∀ s, s<9 → newField (slotValue (canonicalCapSlot s) (F s) f) (canonicalCapSlot s)
        (lP footP 1 (layoutOf footP 1 e0)) gab=F s gab.1)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    valueOf footP (baseHeight 1 t) nu O 1 e0 q k.val=
      sumPoint 9 (fun s => scale2 (slotWeight t s) (canonicalNominalSlot F nu O s q k.val)) := by
  unfold valueOf
  rw [canonical_fieldOf_slots F t nu O hroot hrec q hq]
  simp only [Option.getD_some]
  rw [triList_getD_labelAt _ k,←canonicalPoint_actual q k]
  unfold fieldAt
  rw [canonical_capS_weighted_slots q hq t (canonicalPoint q k.val),
    canonical_capS_weighted_slots (canonicalRoot (canonicalComponent q))
      (canonicalRoot_lt _ (canonicalComponent_lt q)) t (footP (canonicalComponent q))]
  simpa only [weightedField,canonicalNominalSlot,canonicalSlotValue] using
    nominal_slots_algebra (slotWeight t) (by simp only [slotWeight,ite_true])
      (fun s => canonicalCapSlot s q (canonicalPoint q k.val))
      (fun s => canonicalCapSlot s (canonicalRoot (canonicalComponent q)) (footP (canonicalComponent q)))
      (fun s => F s q) (canonicalPhase nu O (canonicalComponent q)) (canonicalPoint q k.val)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonical_valueOf_slots
