module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.SlotCandidateFields
public import ConvexUnfolding.Nets.Tables.SlotCheckFrac
/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Canonical local slot recurrences, edges 800 to 831
Only local recurrence data/checks; no unproved global field identity is asserted.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered.CanonicalData
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_25_c0 : (List.range' 800 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_25_c1 : (List.range' 808 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_25_c2 : (List.range' 816 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_25_c3 : (List.range' 824 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem slot_checks_25 : (List.range' 800 32).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  FastTable.join _ 800 8 24 slot_checks_25_c0
    (FastTable.join _ 808 8 16 slot_checks_25_c1
    (FastTable.join _ 816 8 8 slot_checks_25_c2
    (slot_checks_25_c3)))

end ConvexUnfolding.SectionJ.Registered.CanonicalData
#print axioms ConvexUnfolding.SectionJ.Registered.CanonicalData.slot_checks_25
