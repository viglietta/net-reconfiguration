module
public import ConvexUnfolding.Nets.Tables.SlotGeometryTables
public import ConvexUnfolding.Nets.Tables.SlotEdgeLabels
/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Canonical slot hinge labels 1600 through 1615
Only small natural-number labels and selected-edge coverage are checked here.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered.CanonicalData
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem slot_geometry_25_part0 : (List.range' 1600 16).all candidateGeometryCheck=true := by
  rw [← candidateGeometryCheckF_eq]; decide +kernel

end ConvexUnfolding.SectionJ.Registered.CanonicalData
