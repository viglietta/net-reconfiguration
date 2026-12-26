module
public import ConvexUnfolding.Nets.Tables.SlotCoverage00
public import ConvexUnfolding.Nets.Tables.SlotCoverage01
public import ConvexUnfolding.Nets.Tables.SlotCoverage02
public import ConvexUnfolding.Nets.Tables.SlotCoverage03
public import ConvexUnfolding.Nets.Tables.SlotCoverage04
public import ConvexUnfolding.Nets.Tables.SlotCoverage05
public import ConvexUnfolding.Nets.Tables.SlotCoverage06
public import ConvexUnfolding.Nets.Tables.SlotCoverage07
public import ConvexUnfolding.Nets.Tables.SlotCoverage08
public import ConvexUnfolding.Nets.Tables.SlotCoverage09
public import ConvexUnfolding.Nets.Tables.SlotCoverage10
public import ConvexUnfolding.Nets.Tables.SlotCoverage11
public import ConvexUnfolding.Nets.Tables.SlotCoverage12
public import ConvexUnfolding.Nets.Tables.SlotCoverage13
public import ConvexUnfolding.Nets.Tables.SlotCoverage14
public import ConvexUnfolding.Nets.Tables.SlotCoverage15
public import ConvexUnfolding.Nets.Tables.SlotCoverage16
public import ConvexUnfolding.Nets.Tables.SlotCoverage17
public import ConvexUnfolding.Nets.Tables.SlotCoverage18
public import ConvexUnfolding.Nets.Tables.SlotCoverage19
public import ConvexUnfolding.Nets.Tables.SlotCoverage20
public import ConvexUnfolding.Nets.Tables.SlotCoverage21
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
def all_coverage_checks_blocks : List (List Nat) := [
  List.range' 0 128,
  List.range' 128 128,
  List.range' 256 128,
  List.range' 384 128,
  List.range' 512 128,
  List.range' 640 128,
  List.range' 768 128,
  List.range' 896 128,
  List.range' 1024 128,
  List.range' 1152 128,
  List.range' 1280 128,
  List.range' 1408 128,
  List.range' 1536 128,
  List.range' 1664 128,
  List.range' 1792 128,
  List.range' 1920 128,
  List.range' 2048 128,
  List.range' 2176 128,
  List.range' 2304 128,
  List.range' 2432 128,
  List.range' 2560 128,
  List.range' 2688 9]

theorem all_coverage_checks_blocks_eq : all_coverage_checks_blocks.flatten=List.range 2697 := by decide +kernel

theorem all_coverage_checks : (List.range 2697).all candidateCoverCheck=true := by
  rw [←all_coverage_checks_blocks_eq,List.all_flatten]
  simp only [all_coverage_checks_blocks,List.all_cons,List.all_nil,
    slot_coverage_00,
    slot_coverage_01,
    slot_coverage_02,
    slot_coverage_03,
    slot_coverage_04,
    slot_coverage_05,
    slot_coverage_06,
    slot_coverage_07,
    slot_coverage_08,
    slot_coverage_09,
    slot_coverage_10,
    slot_coverage_11,
    slot_coverage_12,
    slot_coverage_13,
    slot_coverage_14,
    slot_coverage_15,
    slot_coverage_16,
    slot_coverage_17,
    slot_coverage_18,
    slot_coverage_19,
    slot_coverage_20,
    slot_coverage_21,Bool.and_true]

end ConvexUnfolding.SectionJ.Registered.CanonicalData
#print axioms ConvexUnfolding.SectionJ.Registered.CanonicalData.all_coverage_checks
