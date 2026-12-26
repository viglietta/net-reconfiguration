module

public import ConvexUnfolding.Nets.Heights.Nondegenerate
public import ConvexUnfolding.Nets.Heights.Obligations
public import ConvexUnfolding.Nets.Body.Closed

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Bridges from REF: the footprint hypothesis and Lemma 6.7 are discharged

Module `ConvexUnfolding.Nets.Heights.Bridges`,
namespace `ConvexUnfolding.SectionI.Ext`.

Track REF (`ConvexUnfolding.Nets.Body.Stable`, `ConvexUnfolding.Nets.Body.Closed`) proved `PointsStable H x`, `HeightsSelected H x`
(on the exact definitions of `ConvexUnfolding.Nets.Heights.Congruence`) and `FootprintPoints` (on the table
`Cert.vtab`). This module turns them into the hypotheses used by HGT.

Proved (no hypotheses beyond those displayed):
* `footprintVtab`: `FootprintVtab x` for every valid word `x` (the M3b hypothesis);
* `twoPasses`: `TwoPasses H x` for every `H`, `x` (Lemma 6.7);
* `layout_det_pos_valid`: every layout triangle of a decoded state of a valid word is
  nondegenerate (M3b, now unconditional);
* `x1_row_gap_ref`: Lemma 6.8 (the X1 row gap at `H̄ = coeffHeight`) with only the three
  hypotheses `StateRowBound` (all valid words), `DiagonalForm x` and `NoZeroRow x` left.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength rowGapExponent)
open ConvexUnfolding.SectionC.DyadicBounds (radius)

/-- REF's footprint table is HGT's `fpPt` on template labels. -/
theorem footTable_eq_fpPt (w : Nat) (hw : w<901) : Con.RefSem.footTable w=fpPt w := by
  have hl : w<Cert.vtab.length := by rw [Con.RefSem.vtab_length]; exact hw
  unfold Con.RefSem.footTable fpPt fpX fpY
  rw [List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  simp only [Option.getD_some, Rat.div_def, Rat.one_mul]

/-- **The M3b footprint hypothesis holds for every valid word** (from REF's `footprintPoints`). -/
theorem footprintVtab (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    FootprintVtab x := by
  intro o ho w hw
  rw [Con.RefSem.footprintPoints x src hx o ho _ (notSrc_shift _ _), Con.RefSem.unshift_shift]
  exact footTable_eq_fpPt w hw

/-- **Lemma 6.7 holds for every `H` and `x`** (REF's `pointsStable`, `heightsSelected`). -/
theorem twoPasses (H : W → Nat) (x : W) : TwoPasses H x :=
  twoPasses_of_con H x (Con.RefSem.pointsStable H x) (Con.RefSem.heightsSelected H x)

/-- **M3b, unconditional:** every layout triangle of a decoded state of a valid word is
nondegenerate (positive determinant, the triangle tested by X's `x1Of`). -/
theorem layout_det_pos_valid (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o)
    (e : List Bool) (hd : decode (srcN x) e=true) (q : Nat) (hq : q<1797) :
    0<det2 (sub2 ((layoutTri (refP o) (srcN x) e q).getD 1 (0,0)) ((layoutTri (refP o) (srcN x) e q).getD 0 (0,0)))
      (sub2 ((layoutTri (refP o) (srcN x) e q).getD 2 (0,0)) ((layoutTri (refP o) (srcN x) e q).getD 0 (0,0))) :=
  preliminary_layout_det_pos x (footprintVtab x src hx) o ho e hd q hq

/-- **Lemma 6.8 (X1 row gap) with Lemma 6.7 discharged**: only `StateRowBound`, `DiagonalForm x`
and `NoZeroRow x` remain as hypotheses. -/
theorem x1_row_gap_ref (hS : ∀ x src, BinarySource.parse x=some src → StateRowBound x)
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (hD : DiagonalForm x) (hZ : NoZeroRow x)
    (o o' : SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o)
    (ho' : Con.reference coeffHeight x=some o')
    (e : List Bool) (he : e.length=2697) (hd : decode (srcN x) e=true) (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r) :
    radius (rowGapExponent (coeffHeight x))≤rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r ∨
      rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≤-radius (rowGapExponent (coeffHeight x)) :=
  x1_row_gap hS x src hx hD hZ (twoPasses coeffHeight x) o o' ho ho' e he hd hel f g r hr

end ConvexUnfolding.SectionI.Ext
