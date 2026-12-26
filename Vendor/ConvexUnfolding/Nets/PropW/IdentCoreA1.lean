module

public import ConvexUnfolding.Nets.PropW.IdentCoreA0

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item 3: kernel checks of the touching core of A, part 2/2

Module `ConvexUnfolding.Nets.PropW.IdentCoreA1`, namespace `ConvexUnfolding.SectionI.PropW.IdentCore`.
Kernel runs of `IdentCheck.coreOK` on chunks of 400 core entries of assembly A (split from
`ConvexUnfolding.Nets.PropW.IdentCore` to keep each compile short). Assembled in `ConvexUnfolding.Nets.PropW.IdentCore` (`coreA_ok`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.IdentCore


open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatData
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.FlatBind
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.IdentData

theorem cA27 : (List.range' 10800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA28 : (List.range' 11200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA29 : (List.range' 11600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA30 : (List.range' 12000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA31 : (List.range' 12400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA32 : (List.range' 12800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA33 : (List.range' 13200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA34 : (List.range' 13600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA35 : (List.range' 14000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA36 : (List.range' 14400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA37 : (List.range' 14800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA38 : (List.range' 15200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA39 : (List.range' 15600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA40 : (List.range' 16000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA41 : (List.range' 16400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA42 : (List.range' 16800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA43 : (List.range' 17200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA44 : (List.range' 17600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA45 : (List.range' 18000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA46 : (List.range' 18400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA47 : (List.range' 18800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA48 : (List.range' 19200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA49 : (List.range' 19600 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA50 : (List.range' 20000 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA51 : (List.range' 20400 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA52 : (List.range' 20800 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA53 : (List.range' 21200 400).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
theorem cA54 : (List.range' 21600 239).all (fun k => coreOK nA pt faceA' hsA 1749 labIA (coreA k))=true := by
  decide +kernel
end ConvexUnfolding.SectionI.PropW.IdentCore
