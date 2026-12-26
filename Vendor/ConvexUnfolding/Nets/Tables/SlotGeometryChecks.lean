module
public import ConvexUnfolding.Nets.Tables.SlotGeometry00
public import ConvexUnfolding.Nets.Tables.SlotGeometry01
public import ConvexUnfolding.Nets.Tables.SlotGeometry02
public import ConvexUnfolding.Nets.Tables.SlotGeometry03
public import ConvexUnfolding.Nets.Tables.SlotGeometry04
public import ConvexUnfolding.Nets.Tables.SlotGeometry05
public import ConvexUnfolding.Nets.Tables.SlotGeometry06
public import ConvexUnfolding.Nets.Tables.SlotGeometry07
public import ConvexUnfolding.Nets.Tables.SlotGeometry08
public import ConvexUnfolding.Nets.Tables.SlotGeometry09
public import ConvexUnfolding.Nets.Tables.SlotGeometry10
public import ConvexUnfolding.Nets.Tables.SlotGeometry11
public import ConvexUnfolding.Nets.Tables.SlotGeometry12
public import ConvexUnfolding.Nets.Tables.SlotGeometry13
public import ConvexUnfolding.Nets.Tables.SlotGeometry14
public import ConvexUnfolding.Nets.Tables.SlotGeometry15
public import ConvexUnfolding.Nets.Tables.SlotGeometry16
public import ConvexUnfolding.Nets.Tables.SlotGeometry17
public import ConvexUnfolding.Nets.Tables.SlotGeometry18
public import ConvexUnfolding.Nets.Tables.SlotGeometry19
public import ConvexUnfolding.Nets.Tables.SlotGeometry20
public import ConvexUnfolding.Nets.Tables.SlotGeometry21
public import ConvexUnfolding.Nets.Tables.SlotGeometry22
public import ConvexUnfolding.Nets.Tables.SlotGeometry23
public import ConvexUnfolding.Nets.Tables.SlotGeometry24
public import ConvexUnfolding.Nets.Tables.SlotGeometry25
public import ConvexUnfolding.Nets.Tables.SlotGeometry26
public import ConvexUnfolding.Nets.Tables.SlotGeometry27
public import ConvexUnfolding.Nets.Tables.SlotGeometry28
/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Aggregate bounded canonical field checks
Only small natural-number range concatenation is evaluated in this join.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered.CanonicalData
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def all_geometry_checks_blocks : List (List Nat) := [
  List.range' 0 64,
  List.range' 64 64,
  List.range' 128 64,
  List.range' 192 64,
  List.range' 256 64,
  List.range' 320 64,
  List.range' 384 64,
  List.range' 448 64,
  List.range' 512 64,
  List.range' 576 64,
  List.range' 640 64,
  List.range' 704 64,
  List.range' 768 64,
  List.range' 832 64,
  List.range' 896 64,
  List.range' 960 64,
  List.range' 1024 64,
  List.range' 1088 64,
  List.range' 1152 64,
  List.range' 1216 64,
  List.range' 1280 64,
  List.range' 1344 64,
  List.range' 1408 64,
  List.range' 1472 64,
  List.range' 1536 64,
  List.range' 1600 64,
  List.range' 1664 64,
  List.range' 1728 64,
  List.range' 1792 2]

theorem all_geometry_checks_blocks_eq : all_geometry_checks_blocks.flatten=List.range 1794 := by decide +kernel

theorem all_geometry_checks : (List.range 1794).all candidateGeometryCheck=true := by
  rw [←all_geometry_checks_blocks_eq,List.all_flatten]
  simp only [all_geometry_checks_blocks,List.all_cons,List.all_nil,
    slot_geometry_00,
    slot_geometry_01,
    slot_geometry_02,
    slot_geometry_03,
    slot_geometry_04,
    slot_geometry_05,
    slot_geometry_06,
    slot_geometry_07,
    slot_geometry_08,
    slot_geometry_09,
    slot_geometry_10,
    slot_geometry_11,
    slot_geometry_12,
    slot_geometry_13,
    slot_geometry_14,
    slot_geometry_15,
    slot_geometry_16,
    slot_geometry_17,
    slot_geometry_18,
    slot_geometry_19,
    slot_geometry_20,
    slot_geometry_21,
    slot_geometry_22,
    slot_geometry_23,
    slot_geometry_24,
    slot_geometry_25,
    slot_geometry_26,
    slot_geometry_27,
    slot_geometry_28,Bool.and_true]

end ConvexUnfolding.SectionJ.Registered.CanonicalData
#print axioms ConvexUnfolding.SectionJ.Registered.CanonicalData.all_geometry_checks
