module

public import ConvexUnfolding.Nets.Canonical.WCoreAData
public import ConvexUnfolding.Nets.Canonical.WCoreADataT
public import ConvexUnfolding.Nets.Canonical.WGluedClassDataT
public import ConvexUnfolding.Nets.PropW.TreeDataT

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Indexed evaluation of the W-core comparisons

`wCoreACheckF` is `wCoreACheck` with every table lookup done in the indexed tables, and
`wCoreACheckF_eq` proves the two functions equal. The certificates evaluate `wCoreACheckF`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.IdentCore

noncomputable section

/-- `wGlueA` with an indexed table. -/
def wGlueAF (f k : Nat) : Nat := (FastTable.lk2 0 wGlueADataT f >>> (13*k))%8192

theorem wGlueAF_eq : wGlueAF = wGlueA := by
  funext f k
  unfold wGlueAF wGlueA lk
  rw [wGlueADataT_eq, FastTable.lk2_ofChunks]

/-- `wCoreRowA` with indexed tables. -/
def wCoreRowAF (i : Nat) : Nat :=
  if i<23102 then FastTable.lk2 0 rpAT i else FastTable.lk2 0 etAT (8*(i-23102))

theorem wCoreRowAF_eq : wCoreRowAF = wCoreRowA := by
  funext i
  unfold wCoreRowAF wCoreRowA lk
  rw [rpAT_eq, etAT_eq, FastTable.lk2_ofChunks, FastTable.lk2_ofChunks]

/-- `wCoreACheck` with indexed tables. -/
def wCoreACheckF (i : Nat) : Bool :=
  wCoreProfile fcA wGlueAF wCoreRowAF 25585 3 vRec (coreA i) (FastTable.lk2 0 wCoreADataT i)

theorem wCoreACheckF_eq : wCoreACheckF = wCoreACheck := by
  funext i
  unfold wCoreACheckF wCoreACheck lk
  rw [wGlueAF_eq, wCoreRowAF_eq, wCoreADataT_eq, FastTable.lk2_ofChunks]

end

end ConvexUnfolding.SectionJ.Canonical
