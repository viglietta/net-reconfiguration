module

public import ConvexUnfolding.Nets.Canonical.RowMargin
public import ConvexUnfolding.Nets.Tables.NominalSlotData
public import ConvexUnfolding.Nets.Tables.SlotCandidateFields

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Contact acceptance from concrete canonical row margin checks

The coefficient function below is the registered candidate vertex-slot
family with its exact nominal phases and root-port correction. No row
coefficients are stored separately. Bounded subsequent checks validate the
listed contacts; the registered component binds the candidate to Ext.valueOf.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Registered

abbrev ContactCode := Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)
abbrev RowCode := Nat × Nat × Nat × Nat × Bool

def contactRow (c : ContactCode) (a : RowCode) : Row := CanB.rowOf (CanB.triL c.2.1) (CanB.triL c.1) a

def contactCoefficients (V : Nat → Nat → Nat → Q2) (c : ContactCode) (a : RowCode) : Nat → Rat :=
  rowSlot V c.2.1 c.1 (contactRow c a)

def contactMarginCheck (V : Nat → Nat → Nat → Q2) (c : ContactCode) : Bool :=
  if c.2.2.1=0 then true else
    c.2.2.2.all (fun a => (checkedSign (contactCoefficients V c a)).isSome) &&
    (if c.2.2.1=1 then
      c.2.2.2.any (fun a => checkedSign (contactCoefficients V c a)==some true)
    else c.2.2.2.all (fun a => checkedSign (contactCoefficients V c a)==some true))

theorem contactMarginCheck_sound (V : Nat → Nat → Nat → Q2) (c : ContactCode)
    (hc : contactMarginCheck V c=true) (N T : Nat) (hT : 1≤T) :
    acceptFirstOrder (CanB.expectC (CanB.triL c.2.1) (CanB.triL c.1) c.2.2.1 c.2.2.2)
      (fun r => slotRowValue (rowSlot V c.2.1 c.1 r) (boxParameter N T))=true := by
  unfold contactMarginCheck at hc
  unfold CanB.expectC
  split
  · rfl
  · rename_i h0
    rw [ite_eq_right h0] at hc
    simp only [Bool.and_eq_true] at hc
    split
    · rename_i h1
      rw [ite_eq_left h1] at hc
      apply CanB.accept_point
      · intro r hr
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
        exact checkedSign_nonzero (contactCoefficients V c a)
          (List.all_eq_true.mp hc.1 a ha) N T hT
      · have hp := hc.2
        simp only [List.any_eq_true,beq_iff_eq] at hp
        obtain ⟨a,ha,hsg⟩ := hp
        refine ⟨contactRow c a,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
        exact checkedSign_positive (contactCoefficients V c a) hsg N T hT
    · rename_i h1
      rw [ite_eq_right h1] at hc
      apply CanB.accept_edge
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      have hs := List.all_eq_true.mp hc.2 a ha
      exact checkedSign_positive (contactCoefficients V c a) (by simpa only [beq_iff_eq] using hs) N T hT

noncomputable def nominalSlots : Nat → Nat → Nat → Q2 :=
  canonicalNominalSlot CanonicalData.candidateField Ext.nuC Ext.circumC

noncomputable def nominalContactCheck (c : ContactCode) : Bool := contactMarginCheck nominalSlots c

noncomputable def nominalSlotValue (N T q k : Nat) : Q2 :=
  sumPoint 9 (fun s => scale2 (slotWeight (boxParameter N T) s) (nominalSlots s q k))

theorem nominalContactCheck_sound (c : ContactCode) (hc : nominalContactCheck c=true)
    (N T : Nat) (hT : 1≤T) :
    acceptFirstOrder (CanB.expectC (CanB.triL c.2.1) (CanB.triL c.1) c.2.2.1 c.2.2.2)
      (fun r => det2 r.2.2 (sub2 (nominalSlotValue N T c.1 r.2.1)
        (nominalSlotValue N T c.2.1 r.1)))=true := by
  have hv : (fun r : Row => det2 r.2.2 (sub2 (nominalSlotValue N T c.1 r.2.1)
      (nominalSlotValue N T c.2.1 r.1)))=
      (fun r => slotRowValue (rowSlot nominalSlots c.2.1 c.1 r) (boxParameter N T)) := by
    funext r
    exact row_from_vertex_slots nominalSlots (boxParameter N T) c.2.1 c.1 r
  rw [hv]
  exact contactMarginCheck_sound nominalSlots c hc N T hT

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.nominalContactCheck_sound
