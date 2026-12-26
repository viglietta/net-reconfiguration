module
public import ConvexUnfolding.Nets.Tables.SlotGeometry25Part0
public import ConvexUnfolding.Nets.Tables.SlotGeometry25Part1
public import ConvexUnfolding.Nets.Tables.SlotGeometry25Part2
public import ConvexUnfolding.Nets.Tables.SlotGeometry25Part3
/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Canonical slot hinge labels 1600 through 1663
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
theorem slot_geometry_25 : (List.range' 1600 64).all candidateGeometryCheck=true := by
  change (List.range' 1600 (16+(16+(16+16)))).all candidateGeometryCheck=true
  rw [←List.range'_append_1,←List.range'_append_1 (s:=1600+16) (m:=16) (n:=16+16),
    ←List.range'_append_1 (s:=1600+16+16) (m:=16) (n:=16)]
  simp only [List.all_append,Nat.reduceAdd,slot_geometry_25_part0,slot_geometry_25_part1,slot_geometry_25_part2,
    slot_geometry_25_part3,Bool.and_self]

end ConvexUnfolding.SectionJ.Registered.CanonicalData
