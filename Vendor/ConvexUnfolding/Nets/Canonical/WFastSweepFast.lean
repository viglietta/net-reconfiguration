module

public import ConvexUnfolding.Nets.Canonical.WFastSweepDataT
public import ConvexUnfolding.Nets.Canonical.WFastSweepDataTC

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Indexed evaluation of the fast sweep

`sweepF` is `sweep` with its arrays looked up in indexed tables, and `sweepF_eq` proves the two
equal. The sweep certificates evaluate `sweepF`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical.FastSweep
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

def indexCodeF (i : Nat) : Nat := FastTable.lkc 32 0 codesT i

theorem indexCodeF_eq : indexCodeF = indexCode := by
  funext i
  unfold indexCodeF indexCode atIndex
  rw [codesT_eq, FastTable.lkc_ofArrays]

def componentF (i j : Nat) : Int :=
  FastTable.lkc 32 0 coordinatesT ((indexCodeF i >>> (33+12*j))%4096)

theorem componentF_eq : componentF = component := by
  funext i j
  unfold componentF component atIndex
  rw [indexCodeF_eq, coordinatesT_eq, FastTable.lkc_ofArrays]

def sweepF : WSweep where
  rank i := indexCodeF i%2048
  face i := (indexCodeF i >>> 11)%2048
  cut i := (indexCodeF i >>> 22)%2048
  low i := componentF i 0
  high i := componentF i 1
  bottom i := componentF i 2
  top i := componentF i 3
  next i j := (FastTable.lkc 32 0 packedT ((indexCodeF i >>> 81)+j/16) >>> (16*(j%16)))%65536

theorem sweepF_eq : sweepF = sweep := by
  unfold sweepF sweep
  rw [indexCodeF_eq, componentF_eq, packedT_eq]
  simp only [FastTable.lkc_ofArrays, atIndex]

end ConvexUnfolding.SectionJ.Canonical.FastSweep
