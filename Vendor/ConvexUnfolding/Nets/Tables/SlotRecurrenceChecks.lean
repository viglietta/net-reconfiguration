module
public import ConvexUnfolding.Nets.Tables.SlotChecks00
public import ConvexUnfolding.Nets.Tables.SlotChecks01
public import ConvexUnfolding.Nets.Tables.SlotChecks02
public import ConvexUnfolding.Nets.Tables.SlotChecks03
public import ConvexUnfolding.Nets.Tables.SlotChecks04
public import ConvexUnfolding.Nets.Tables.SlotChecks05
public import ConvexUnfolding.Nets.Tables.SlotChecks06
public import ConvexUnfolding.Nets.Tables.SlotChecks07
public import ConvexUnfolding.Nets.Tables.SlotChecks08
public import ConvexUnfolding.Nets.Tables.SlotChecks09
public import ConvexUnfolding.Nets.Tables.SlotChecks10
public import ConvexUnfolding.Nets.Tables.SlotChecks11
public import ConvexUnfolding.Nets.Tables.SlotChecks12
public import ConvexUnfolding.Nets.Tables.SlotChecks13
public import ConvexUnfolding.Nets.Tables.SlotChecks14
public import ConvexUnfolding.Nets.Tables.SlotChecks15
public import ConvexUnfolding.Nets.Tables.SlotChecks16
public import ConvexUnfolding.Nets.Tables.SlotChecks17
public import ConvexUnfolding.Nets.Tables.SlotChecks18
public import ConvexUnfolding.Nets.Tables.SlotChecks19
public import ConvexUnfolding.Nets.Tables.SlotChecks20
public import ConvexUnfolding.Nets.Tables.SlotChecks21
public import ConvexUnfolding.Nets.Tables.SlotChecks22
public import ConvexUnfolding.Nets.Tables.SlotChecks23
public import ConvexUnfolding.Nets.Tables.SlotChecks24
public import ConvexUnfolding.Nets.Tables.SlotChecks25
public import ConvexUnfolding.Nets.Tables.SlotChecks26
public import ConvexUnfolding.Nets.Tables.SlotChecks27
public import ConvexUnfolding.Nets.Tables.SlotChecks28
public import ConvexUnfolding.Nets.Tables.SlotChecks29
public import ConvexUnfolding.Nets.Tables.SlotChecks30
public import ConvexUnfolding.Nets.Tables.SlotChecks31
public import ConvexUnfolding.Nets.Tables.SlotChecks32
public import ConvexUnfolding.Nets.Tables.SlotChecks33
public import ConvexUnfolding.Nets.Tables.SlotChecks34
public import ConvexUnfolding.Nets.Tables.SlotChecks35
public import ConvexUnfolding.Nets.Tables.SlotChecks36
public import ConvexUnfolding.Nets.Tables.SlotChecks37
public import ConvexUnfolding.Nets.Tables.SlotChecks38
public import ConvexUnfolding.Nets.Tables.SlotChecks39
public import ConvexUnfolding.Nets.Tables.SlotChecks40
public import ConvexUnfolding.Nets.Tables.SlotChecks41
public import ConvexUnfolding.Nets.Tables.SlotChecks42
public import ConvexUnfolding.Nets.Tables.SlotChecks43
public import ConvexUnfolding.Nets.Tables.SlotChecks44
public import ConvexUnfolding.Nets.Tables.SlotChecks45
public import ConvexUnfolding.Nets.Tables.SlotChecks46
public import ConvexUnfolding.Nets.Tables.SlotChecks47
public import ConvexUnfolding.Nets.Tables.SlotChecks48
public import ConvexUnfolding.Nets.Tables.SlotChecks49
public import ConvexUnfolding.Nets.Tables.SlotChecks50
public import ConvexUnfolding.Nets.Tables.SlotChecks51
public import ConvexUnfolding.Nets.Tables.SlotChecks52
public import ConvexUnfolding.Nets.Tables.SlotChecks53
public import ConvexUnfolding.Nets.Tables.SlotChecks54
public import ConvexUnfolding.Nets.Tables.SlotChecks55
public import ConvexUnfolding.Nets.Tables.SlotChecks56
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
def all_slot_checks_blocks : List (List Nat) := [
  List.range' 0 32,
  List.range' 32 32,
  List.range' 64 32,
  List.range' 96 32,
  List.range' 128 32,
  List.range' 160 32,
  List.range' 192 32,
  List.range' 224 32,
  List.range' 256 32,
  List.range' 288 32,
  List.range' 320 32,
  List.range' 352 32,
  List.range' 384 32,
  List.range' 416 32,
  List.range' 448 32,
  List.range' 480 32,
  List.range' 512 32,
  List.range' 544 32,
  List.range' 576 32,
  List.range' 608 32,
  List.range' 640 32,
  List.range' 672 32,
  List.range' 704 32,
  List.range' 736 32,
  List.range' 768 32,
  List.range' 800 32,
  List.range' 832 32,
  List.range' 864 32,
  List.range' 896 32,
  List.range' 928 32,
  List.range' 960 32,
  List.range' 992 32,
  List.range' 1024 32,
  List.range' 1056 32,
  List.range' 1088 32,
  List.range' 1120 32,
  List.range' 1152 32,
  List.range' 1184 32,
  List.range' 1216 32,
  List.range' 1248 32,
  List.range' 1280 32,
  List.range' 1312 32,
  List.range' 1344 32,
  List.range' 1376 32,
  List.range' 1408 32,
  List.range' 1440 32,
  List.range' 1472 32,
  List.range' 1504 32,
  List.range' 1536 32,
  List.range' 1568 32,
  List.range' 1600 32,
  List.range' 1632 32,
  List.range' 1664 32,
  List.range' 1696 32,
  List.range' 1728 32,
  List.range' 1760 32,
  List.range' 1792 2]

theorem all_slot_checks_blocks_eq : all_slot_checks_blocks.flatten=List.range 1794 := by decide +kernel

theorem all_slot_checks : (List.range 1794).all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i))=true := by
  rw [←all_slot_checks_blocks_eq,List.all_flatten]
  simp only [all_slot_checks_blocks,List.all_cons,List.all_nil,
    slot_checks_00,
    slot_checks_01,
    slot_checks_02,
    slot_checks_03,
    slot_checks_04,
    slot_checks_05,
    slot_checks_06,
    slot_checks_07,
    slot_checks_08,
    slot_checks_09,
    slot_checks_10,
    slot_checks_11,
    slot_checks_12,
    slot_checks_13,
    slot_checks_14,
    slot_checks_15,
    slot_checks_16,
    slot_checks_17,
    slot_checks_18,
    slot_checks_19,
    slot_checks_20,
    slot_checks_21,
    slot_checks_22,
    slot_checks_23,
    slot_checks_24,
    slot_checks_25,
    slot_checks_26,
    slot_checks_27,
    slot_checks_28,
    slot_checks_29,
    slot_checks_30,
    slot_checks_31,
    slot_checks_32,
    slot_checks_33,
    slot_checks_34,
    slot_checks_35,
    slot_checks_36,
    slot_checks_37,
    slot_checks_38,
    slot_checks_39,
    slot_checks_40,
    slot_checks_41,
    slot_checks_42,
    slot_checks_43,
    slot_checks_44,
    slot_checks_45,
    slot_checks_46,
    slot_checks_47,
    slot_checks_48,
    slot_checks_49,
    slot_checks_50,
    slot_checks_51,
    slot_checks_52,
    slot_checks_53,
    slot_checks_54,
    slot_checks_55,
    slot_checks_56,Bool.and_true]

end ConvexUnfolding.SectionJ.Registered.CanonicalData
#print axioms ConvexUnfolding.SectionJ.Registered.CanonicalData.all_slot_checks
