module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.SlotCandidateFields
public import ConvexUnfolding.Nets.Tables.SlotCheckFrac
/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Canonical local slot recurrences, edges 192 to 223
Only local recurrence data/checks; no unproved global field identity is asserted.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered.CanonicalData
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_06_c0 : (List.range' 192 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_06_c1 : (List.range' 200 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_06_c2 : (List.range' 208 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem slot_checks_06_c3 : (List.range' 216 8).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  SlotFrac.slotBlock_of_N _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem slot_checks_06 : (List.range' 192 32).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true :=
  FastTable.join _ 192 8 24 slot_checks_06_c0
    (FastTable.join _ 200 8 16 slot_checks_06_c1
    (FastTable.join _ 208 8 8 slot_checks_06_c2
    (slot_checks_06_c3)))

end ConvexUnfolding.SectionJ.Registered.CanonicalData
#print axioms ConvexUnfolding.SectionJ.Registered.CanonicalData.slot_checks_06
