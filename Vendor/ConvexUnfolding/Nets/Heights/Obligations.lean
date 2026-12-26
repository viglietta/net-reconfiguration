module

public import ConvexUnfolding.Nets.Heights.Congruence

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The open obligations behind `StateRowBound` and Lemma 6.8, as named Props

Module `ConvexUnfolding.Nets.Heights.Obligations`, namespace `ConvexUnfolding.SectionI.Ext`.

* `RefHeightDenominators C_D` (**M7(b)**, to be provided by SB, item SB2): for every valid
  word, the denominators of the preliminary reference heights at all non-source, non-birth labels
  divide one `D ≤ 2^(9·bitlen T + C_D)` (i.e. `log2 D_T ≤ 9·LT + C_D`, POLYNOMIAL_TIME §6).
  It is a **parameter** here; nothing is assumed about it beyond its statement.
* `x1_row_gap_con`: the X1 row gap (Lemma 6.8) with Lemma 6.7 replaced by the two CON facts
  `PointsStable` and `HeightsSelected` (`twoPasses_of_con`).

Nothing new is proved about the production rows here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength rowGapExponent)
open ConvexUnfolding.SectionC.DyadicBounds (radius)

/-- The 136 active birth labels. -/
def birthLabels : List Nat := activeBirths.map (fun b => b.1)

/-- **M7(b) (SB2): `log2 D_T ≤ 9·LT + C_D`** for the preliminary reference heights. -/
def RefHeightDenominators (C_D : Nat) : Prop :=
  ∀ x src, BinarySource.parse x=some src → ∀ o, Con.preliminary x=some o →
    ∃ D : Nat, 0<D ∧ D≤2^(9*bitLength (srcT x)+C_D) ∧
      ∀ v, NotSrc (srcN x) v → v∉birthLabels → (refH o v).den∣D

/-- **X1 row gap from the CON facts** (Lemma 6.8 with Lemma 6.7 discharged by
`twoPasses_of_con`). -/
theorem x1_row_gap_con (hS : ∀ x src, BinarySource.parse x=some src → StateRowBound x)
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (hD : DiagonalForm x) (hZ : NoZeroRow x)
    (hP : PointsStable coeffHeight x) (hH : HeightsSelected coeffHeight x)
    (o o' : SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o)
    (ho' : Con.reference coeffHeight x=some o')
    (e : List Bool) (he : e.length=2697) (hd : decode (srcN x) e=true) (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r) :
    radius (rowGapExponent (coeffHeight x))≤rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r ∨
      rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≤-radius (rowGapExponent (coeffHeight x)) :=
  x1_row_gap hS x src hx hD hZ (twoPasses_of_con coeffHeight x hP hH) o o' ho ho' e he hd hel f g r hr

end ConvexUnfolding.SectionI.Ext
