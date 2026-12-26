module

public import ConvexUnfolding.Nets.Canonical.WFieldA10
public import ConvexUnfolding.Nets.Canonical.WFieldA10T
public import ConvexUnfolding.Nets.Canonical.WTreeA

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Assembly A, slot 10, check checks 0 through 3
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot10

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem stepBlock0 : (aBlocks.getD 0 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock1 : (aBlocks.getD 1 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock2 : (aBlocks.getD 2 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock3 : (aBlocks.getD 3 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock4 : (aBlocks.getD 4 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock5 : (aBlocks.getD 5 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock6 : (aBlocks.getD 6 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock7 : (aBlocks.getD 7 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock8 : (aBlocks.getD 8 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock9 : (aBlocks.getD 9 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock10 : (aBlocks.getD 10 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock11 : (aBlocks.getD 11 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock12 : (aBlocks.getD 12 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock13 : (aBlocks.getD 13 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock14 : (aBlocks.getD 14 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock15 : (aBlocks.getD 15 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock16 : (aBlocks.getD 16 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock17 : (aBlocks.getD 17 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock18 : (aBlocks.getD 18 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock19 : (aBlocks.getD 19 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock20 : (aBlocks.getD 20 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock21 : (aBlocks.getD 21 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock22 : (aBlocks.getD 22 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock23 : (aBlocks.getD 23 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock24 : (aBlocks.getD 24 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock25 : (aBlocks.getD 25 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock26 : (aBlocks.getD 26 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock27 : (aBlocks.getD 27 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock28 : (aBlocks.getD 28 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock29 : (aBlocks.getD 29 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock30 : (aBlocks.getD 30 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock31 : (aBlocks.getD 31 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock32 : (aBlocks.getD 32 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock33 : (aBlocks.getD 33 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock34 : (aBlocks.getD 34 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock35 : (aBlocks.getD 35 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock36 : (aBlocks.getD 36 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock37 : (aBlocks.getD 37 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock38 : (aBlocks.getD 38 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock39 : (aBlocks.getD 39 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock40 : (aBlocks.getD 40 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock41 : (aBlocks.getD 41 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock42 : (aBlocks.getD 42 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock43 : (aBlocks.getD 43 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock44 : (aBlocks.getD 44 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock45 : (aBlocks.getD 45 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock46 : (aBlocks.getD 46 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock47 : (aBlocks.getD 47 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock48 : (aBlocks.getD 48 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock49 : (aBlocks.getD 49 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock50 : (aBlocks.getD 50 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock51 : (aBlocks.getD 51 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock52 : (aBlocks.getD 52 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock53 : (aBlocks.getD 53 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock54 : (aBlocks.getD 54 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock55 : (aBlocks.getD 55 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock56 : (aBlocks.getD 56 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock57 : (aBlocks.getD 57 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock58 : (aBlocks.getD 58 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock59 : (aBlocks.getD 59 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock60 : (aBlocks.getD 60 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock61 : (aBlocks.getD 61 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock62 : (aBlocks.getD 62 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

theorem stepBlock63 : (aBlocks.getD 63 []).all (fun i =>
    stepWitness fcA (zS fcA 10) value (aStep i)) = true :=
  Frac.stepBlock_of_F fcA 10 valueF _ valueF_ok aStep _ (by decide +kernel)

end ConvexUnfolding.SectionJ.Canonical.WSlot10
