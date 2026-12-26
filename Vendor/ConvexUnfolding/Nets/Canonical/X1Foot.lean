module

public import ConvexUnfolding.Nets.Canonical.X1Relabel
public import ConvexUnfolding.Nets.Canonical.X1FlatData
public import ConvexUnfolding.Nets.Body.Closed

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, item (a) with REF's footprint: X1 is one instance on `RefSem.footTable`

Track REF (`ConvexUnfolding.Nets.Body.Closed`) proves that the reference points at the non-source labels are the
literal, input-independent table `RefSem.footTable` (`RefSem.footprint_reference`). With
`x1_eq_local` (`ConvexUnfolding.Nets.Canonical.X1Relabel`) this gives, with no hypothesis beyond validity of the word:

* **`x1_eq_foot`**: for every valid `x` with `Con.reference Hc x = some o` and every mask `e`,
  `x1 Hc x e = x1Of (footTable ∘ un1) (H1 o) nuC circumC 1 e`, where
  `H1 o v = (Con.refPoint o (sourceShift (srcN x) (un1 v))).z` are the reference heights read in
  the one-source labelling. So the flat part of X1 (layout, triangles, contacts) is the same for
  every input; only the heights depend on it (their closed form is REF's `refPoint_box_reference`).
* **`foot_rec`** (kernel check): the recorded Python layout points of the unreflected vertices
  (`X1FlatData.ptsC`, Python labels of the `N = 3` mesh of the recorded instance) are exactly
  `footTable` (901 exact comparisons). So the recorded flat data and REF's footprint agree.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (lk)

/-- **X1 on `Con.reference` is the one-source X1 on REF's footprint table** (no extra hypothesis). -/
theorem x1_eq_foot (Hc : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference Hc x=some o) (e : List Bool) :
    x1 Hc x e=x1Of (fun v => Con.RefSem.footTable (un1 v))
      (fun v => (Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) (un1 v))).z)
      nuC circumC 1 e := by
  apply x1_eq_local Hc x src hx o ho Con.RefSem.footTable
    (fun w => (Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) w)).z)
  · intro w _
    have h := Con.RefSem.footprint_reference Hc x src hx o ho
      (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) w) (notSrc_shift _ w)
    rw [Con.RefSem.unshift_shift] at h
    exact h
  · intro w _; rfl

/-- **The recorded unreflected layout points are REF's footprint** (kernel check; Python labels of
the recorded `N = 3` instance: `w ↦ w` below 285, `w ↦ w + 3` above). -/
theorem foot_rec : (List.range 901).all (fun w =>
    decide (Con.RefSem.footTable w=lk 64 ptsC (0,0) (if w<285 then w else w+3)))=true := by
  decide +kernel

end ConvexUnfolding.SectionI.CanB
