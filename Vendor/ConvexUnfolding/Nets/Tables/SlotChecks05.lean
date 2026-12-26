module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.SlotCandidateFields
public import ConvexUnfolding.Nets.Tables.SlotCheckFrac
/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Canonical local slot recurrences, edges 160 to 191
Only local recurrence data/checks; no unproved global field identity is asserted.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered.CanonicalData
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_05_c0 : (List.range' 160 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_05_c1 : (List.range' 168 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_05_c2 : (List.range' 176 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_05_c3 : (List.range' 184 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem slot_checks_05 : (List.range' 160 32).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  FastTable.join _ 160 8 24 slot_checks_05_c0
    (FastTable.join _ 168 8 16 slot_checks_05_c1
    (FastTable.join _ 176 8 8 slot_checks_05_c2
    (slot_checks_05_c3)))

end ConvexUnfolding.SectionJ.Registered.CanonicalData
#print axioms ConvexUnfolding.SectionJ.Registered.CanonicalData.slot_checks_05
