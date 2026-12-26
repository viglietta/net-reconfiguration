module

public import ConvexUnfolding.Nets.Fibers.CutTree
public import ConvexUnfolding.Nets.TheoremT.Row1

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Development data bundled against TT3's `corT_con_body5`

TT3's `corT_con_body5` (module `ConvexUnfolding.Nets.TheoremT.Row1`, the design notes §6) proves Corollary T for
CON's body with every numerical schedule condition discharged; its Corollary T (i) threshold is
`C5 = tSched H x · (XCO4 16 Bw Rr D o + Γ)`. This module adds, next to the forms 1 (`corT_con_body`)
and 2 (`corT_con_body2`) of `ConvexUnfolding.Nets.Fibers.CutTree` (kept unchanged):
* `C5`, `DevData5` (an unfolding of the checker records and `corT_con_body5`'s conclusion at
  `F = trF m mask`), `CutDataT5`, `RootDataT5`;
* `devData_of_tt5`, `cutDataT_of_5`, `rootDataT_of_5` (into the generic `CutDataT`/`RootDataT`, hence
  into `h2b_of_cutDataT`/`h2a_of_rootDataT`).

With this threshold the side-reserve conditions of `CutCore`/`RootCoreT`/`CB.CutDev` read
`tSched H x · (XCO4 16 Bw Rr D o + Γ) < D0`. What TT still has to supply (named hypotheses of
`corT_con_body5`): the tree ↔ facet identifications (`hfac hzL hzB hhv hHa`), `hpos`, the layout
facts (`htL htB hnd hc0 hc0pos hh0 hHg hU hD hRad`), the box bounds (`hu hv ha hb ≤ 16`,
`hBw4 : Bw ≤ 4`, `hRr16 : Rr ≤ 16`, `hDL`), and the S6 unfolding `Unfolding (trIn m mask) Bod`.
Nothing is assumed here; these are definitions and repackagings.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.CT

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds

/-- Threshold of Corollary T (i) in TT3's `corT_con_body5` (§6). -/
def C5 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D : Nat) : Rat :=
  tSched H x*(XCO4 16 Bw Rr D o+G H x o)

/-- **What TT supplies, form 5.** -/
def DevData5 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D : Nat)
    (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) :
    Prop := DevData m mask X Lay V Bw (C5 H x o Bw Rr D) (G H x o)

theorem devData_of_tt5 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat)
    (D : Nat) (m : MaskAdapter.Mesh) (mask : List Bool) (Bod Lay : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat) (hu : Unfolding (trIn m mask) Bod)
    (hT : CorTF (trF m mask) Bod Lay U (AdmW Bw)
      (tSched H x*(XCO4 16 Bw Rr D o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T)) :
    DevData5 H x o Bw Rr D m mask Bod Lay U := ⟨hu, hT⟩

def CutDataT5 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D : Nat)
    (m : MaskAdapter.Mesh) (mask : List Bool) : Prop :=
  ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat),
    DevData5 H x o Bw Rr D m mask X Lay V ∧ CutCore m mask X Lay V Bw (C5 H x o Bw Rr D) (G H x o)

def RootDataT5 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D : Nat)
    (N : Nat) (mask : List Bool) (c : Nat) (m : MaskAdapter.Mesh) : Prop :=
  ∃ y, Kmask N mask c y ∧ HR.H1Root N mask c y ∧ ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat),
    DevData5 H x o Bw Rr D m mask X Lay V ∧ RootCoreT N mask c y m X Lay V Bw (C5 H x o Bw Rr D) (G H x o)

theorem cutDataT_of_5 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D : Nat)
    (m : MaskAdapter.Mesh) (mask : List Bool) (h : CutDataT5 H x o Bw Rr D m mask) : CutDataT m mask := by
  obtain ⟨X, Lay, V, hD, hc⟩ := h; exact ⟨X, Lay, V, _, _, _, hD, hc⟩

theorem rootDataT_of_5 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat)
    (D : Nat) (N : Nat) (mask : List Bool) (c : Nat) (m : MaskAdapter.Mesh)
    (h : RootDataT5 H x o Bw Rr D N mask c m) : RootDataT N mask c m := by
  obtain ⟨y, h1, h2, X, Lay, V, hD, hc⟩ := h; exact ⟨y, h1, h2, X, Lay, V, _, _, _, hD, hc⟩

end ConvexUnfolding.SectionI.Fib.CT
