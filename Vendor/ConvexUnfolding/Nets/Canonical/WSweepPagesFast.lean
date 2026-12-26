module

public import ConvexUnfolding.Nets.Canonical.WSweepFastT
public import ConvexUnfolding.Nets.Canonical.WFastSweepFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sweep page lookups in literal trees

`codeF`, `coordF` and `wordF` are `SweepBox.code`, `SweepBox.coord` and `SweepBox.word` read from
the literal trees of `ConvexUnfolding.Nets.Canonical.WSweepFastT` instead of literal arrays; `codeF_eq`, `coordF_eq` and
`wordF_eq` prove them equal to the originals. `metaOKF` is `SweepBox.metaOK` with these lookups
and the indexed sweep `FastSweep.sweepF`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical.SweepFast

open ConvexUnfolding.SectionI.PropW

noncomputable section

theorem lookup_pages {α : Type} (P : Nat → Array α) (n c : Nat) (d : α) (i : Nat)
    (h : i / c < n ∨ P (i / c) = #[]) :
    ((pagesOf P n).getD (i / c) []).getD (i % c) d = ((P (i / c))[i % c]?).getD d := by
  have hp : (pagesOf P n).getD (i / c) [] = (P (i / c)).toList := by
    unfold pagesOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hi : i / c < n
    · rw [List.getElem?_range hi]; rfl
    · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
      rw [h.resolve_left hi]; rfl
  rw [hp, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- `SweepBox.code` from the indexed pages. -/
def codeF (i : Nat) : Nat := FastTable.lkc 32 0 metaT i
/-- `SweepBox.word` from the indexed pages. -/
def wordF (r : Nat) : Nat := FastTable.lkc 32 0 wordT r

theorem codeF_eq : codeF = SweepBox.code := by
  funext i
  unfold codeF SweepBox.code
  rw [metaT_eq, FastTable.lkc_ofChunks, lookup_pages]
  by_cases h : i / 32 < 55
  · exact Or.inl h
  · right; unfold SweepBox.metaPage; rw [if_pos (by omega)]

theorem wordF_eq : wordF = SweepBox.word := by
  funext i
  unfold wordF SweepBox.word
  rw [wordT_eq, FastTable.lkc_ofChunks, lookup_pages]
  by_cases h : i / 32 < 254
  · exact Or.inl h
  · right; unfold SweepBox.packedPage; rw [if_pos (by omega)]

/-- `SweepBox.coord` from the indexed pages. -/
def coordF (r : Nat) : Int := FastTable.lkc 32 0 ordT r

theorem coordF_eq : coordF = SweepBox.coord := by
  funext i
  unfold coordF SweepBox.coord
  rw [ordT_eq, FastTable.lkc_ofChunks, lookup_pages]
  by_cases h : i / 32 < 24
  · exact Or.inl h
  · right; unfold SweepBox.ordPage; rw [if_pos (by omega)]

/-- `SweepBox.metaOK` from the indexed pages and the indexed sweep. -/
def metaOKF (i : Nat) :=
  let c := codeF i
  decide (SweepBox.face c=FastSweep.sweepF.face i ∧ SweepBox.face c<1750 ∧
    SweepBox.cut c=FastSweep.sweepF.cut i ∧ SweepBox.cut c≤1750 ∧ SweepBox.bottom c<SweepBox.nCoords ∧
    SweepBox.top c<SweepBox.nCoords ∧ coordF (SweepBox.bottom c)=FastSweep.sweepF.bottom i ∧
    coordF (SweepBox.top c)=FastSweep.sweepF.top i ∧ SweepBox.base c=FastSweep.indexCodeF i >>> 81)

theorem metaOKF_eq : metaOKF = SweepBox.metaOK := by
  funext i
  unfold metaOKF SweepBox.metaOK
  rw [codeF_eq, coordF_eq, FastSweep.sweepF_eq, FastSweep.indexCodeF_eq]

end

end ConvexUnfolding.SectionJ.Canonical.SweepFast
