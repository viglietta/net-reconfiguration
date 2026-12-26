module

public import ConvexUnfolding.Nets.Tables.SlotPropagation
public import ConvexUnfolding.Nets.Tables.FieldCanonical

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Nominal vertex slot formula with the exact three source phases

Each slot subtracts its root cap at the source port. Only slot zero receives
the fixed source phase. The field family F remains an explicit argument.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

def canonicalComponent (q : Nat) : Nat :=
  let lab := lk 64 CanB.DecodeData.L_all 0 q
  if lab=1 then 0 else if lab=141 then 1 else 2

theorem canonicalComponent_lt (q : Nat) : canonicalComponent q<3 := by
  unfold canonicalComponent
  dsimp only
  split <;> first | decide | (split <;> decide)

def canonicalRoot (c : Nat) : Nat := (I0 (portIdx c)).1

noncomputable def canonicalPhase (nu : Rat) (O : Q2) (c : Nat) : Rat × Q2 :=
  (sourcePhases CanB.footP nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)).getD c (0,(0,0))

/-- A directly checkable nominal vertex coefficient in the nine-slot basis. -/
noncomputable def canonicalNominalSlot (F : Nat → Nat → Rat × Q2)
    (nu : Rat) (O : Q2) (s q k : Nat) : Q2 :=
  let c := canonicalComponent q
  let p := canonicalPoint q k
  let raw := sub2 (canonicalSlotValue s q (F s q) p)
    (canonicalCapSlot s (canonicalRoot c) (CanB.footP c))
  if s=0 then
    add2 raw (add2 (canonicalPhase nu O c).2 (scale2 (canonicalPhase nu O c).1 (J2 p)))
  else raw

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonicalComponent_lt
