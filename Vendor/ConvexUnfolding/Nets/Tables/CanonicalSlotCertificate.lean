module

public import ConvexUnfolding.Nets.Tables.SlotRecurrenceChecks
public import ConvexUnfolding.Nets.Tables.SlotGeometryChecks
public import ConvexUnfolding.Nets.Tables.SlotCoverageChecks
public import ConvexUnfolding.Nets.Tables.SlotEdgeMeaning

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Concrete canonical nominal field coefficients from bounded kernel checks

The nominal field coefficient table is identified with the unchanged actual
Ext pipeline. No finite-certificate premise remains in the exported theorem.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.CanB
open CanonicalData

theorem canonical_candidate_cover (x : Nat) (hx : x<2697) : candidateCoverCheck x=true :=
  List.all_eq_true.mp all_coverage_checks x (List.mem_range.mpr hx)

theorem canonical_candidate_geometry (i : Nat) (hi : i<1794) : candidateGeometryCheck i=true :=
  List.all_eq_true.mp all_geometry_checks i (List.mem_range.mpr hi)

theorem canonical_candidate_slot_checks (i : Nat) (hi : i<1794) (s : Nat) (hs : s<9) :
    candidateSlotEdgeCheck s i=true :=
  List.all_eq_true.mp (List.all_eq_true.mp all_slot_checks i (List.mem_range.mpr hi))
    s (List.mem_range.mpr hs)

theorem canonical_candidate_recurrences :
    ∀ f gab, gab∈adjOf (selectedHinges 1 e0 (layoutOf footP 1 e0)) f → ∀ s, s<9 →
      newField (slotValue (canonicalCapSlot s) (candidateField s) f) (canonicalCapSlot s)
        (lP footP 1 (layoutOf footP 1 e0)) gab=candidateField s gab.1 :=
  candidate_actual_recurrences canonical_candidate_cover canonical_candidate_geometry
    canonical_candidate_slot_checks

theorem canonical_candidate_propagate_slots (t : Nat → Rat) (c : Nat) (hc : c<3)
    (q : Nat) (v : Rat × Q2)
    (hv : (propagate footP (baseHeight 1 t) 1 (layoutOf footP 1 e0)
      (selectedHinges 1 e0 (layoutOf footP 1 e0)) (canonicalRoot c)).getD q none=some v) :
    v=weightedField candidateField t q :=
  canonical_propagate_from_slots candidateField t (canonicalRoot c) (canonicalRoot_lt c hc)
    (candidate_actual_roots c hc) canonical_candidate_recurrences q v hv

/-- The exact actual nominal-vertex formula used by canonical contact certificates. -/
theorem canonical_candidate_valueOf_slots (t : Nat → Rat) (nu : Rat) (O : Q2)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    valueOf footP (baseHeight 1 t) nu O 1 e0 q k.val=
      sumPoint 9 (fun s => scale2 (slotWeight t s)
        (canonicalNominalSlot candidateField nu O s q k.val)) :=
  canonical_valueOf_slots candidateField t nu O candidate_actual_roots
    canonical_candidate_recurrences q hq k

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonical_candidate_recurrences
#print axioms ConvexUnfolding.SectionJ.Registered.canonical_candidate_valueOf_slots
