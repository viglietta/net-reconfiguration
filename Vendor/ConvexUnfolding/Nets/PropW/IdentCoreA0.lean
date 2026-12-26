module

public import ConvexUnfolding.Nets.PropW.IdentData
public import ConvexUnfolding.Nets.PropW.IdentDataT

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item 3: kernel checks of the touching core of A, part 1/2

Module `ConvexUnfolding.Nets.PropW.IdentCoreA0`, namespace `ConvexUnfolding.SectionI.PropW.IdentCore`.
Kernel runs of `IdentCheck.coreOK` on chunks of 400 core entries of assembly A (split from
`ConvexUnfolding.Nets.PropW.IdentCore` to keep each compile short). Assembled in `ConvexUnfolding.Nets.PropW.IdentCore` (`coreA_ok`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.IdentCore


open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatData
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.FlatBind
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.IdentData

/-- Labels of the faces of A (F0, F1 with the source corner `A_0` written `100000`). -/
def labIA (i : Nat) : Tri3 := if i<1748 then labA i else labFT.getD (i-1748) (0,0,0)
def hsA (h : Nat) : Nat × Nat × Nat := lk (0,0,0) hingeAT h
def hsB (h : Nat) : Nat × Nat × Nat := lk (0,0,0) hingeBT h
def coreA (k : Nat) : CoreE := unpack (FastTable.lk2 0 coreATT k)

theorem coreA_eq_lk (k : Nat) : coreA k = unpack (lk 0 coreAT k) := by
  unfold coreA lk; rw [coreATT_eq, FastTable.lk2_ofChunks]
def coreB (k : Nat) : CoreE := unpack (lk 0 coreBT k)

theorem cA0 : (List.range' 0 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA1 : (List.range' 400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA2 : (List.range' 800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA3 : (List.range' 1200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA4 : (List.range' 1600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA5 : (List.range' 2000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA6 : (List.range' 2400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA7 : (List.range' 2800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA8 : (List.range' 3200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA9 : (List.range' 3600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA10 : (List.range' 4000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA11 : (List.range' 4400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA12 : (List.range' 4800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA13 : (List.range' 5200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA14 : (List.range' 5600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA15 : (List.range' 6000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA16 : (List.range' 6400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA17 : (List.range' 6800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA18 : (List.range' 7200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA19 : (List.range' 7600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA20 : (List.range' 8000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA21 : (List.range' 8400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA22 : (List.range' 8800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA23 : (List.range' 9200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA24 : (List.range' 9600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA25 : (List.range' 10000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA26 : (List.range' 10400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
end ConvexUnfolding.SectionI.PropW.IdentCore
