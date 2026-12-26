module

public import ConvexUnfolding.Nets.Canonical.WFloorPointsT
public import ConvexUnfolding.Nets.Canonical.WJointCornersT
public import ConvexUnfolding.Nets.Canonical.WFieldA9T

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Floor and joint row checks read from indexed tables

`idAtT` and `entriesT` are `PureKeys.idAt` and `PureKeys.entries` on literal trees.
`floorChunkF` (rounded slot 9 rows) and `jointChunkF` (joint pure rows) are `floorChunk` and
`jointChunk` with every corner and point lookup done in these trees; `floorChunkF_eq` and
`jointChunkF_eq` prove them equal to the originals.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical.PureKeys

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

/-- `idAt` on an indexed table. -/
def idAtT (T : FastTable.Tree (FastTable.Tree Tri3)) (f k : Nat) : Nat :=
  let t := FastTable.lk2 (0,0,0) T f
  if k=0 then t.1 else if k=1 then t.2.1 else t.2.2

theorem idAtT_ofChunks (A : List (List Tri3)) : idAtT (FastTable.ofChunks A) = idAt A := by
  funext f k
  unfold idAtT idAt
  rw [FastTable.lk2_ofChunks]

/-- `entries` on an indexed table of chunks of 32. -/
def entriesT {α : Type} (T : FastTable.Tree (FastTable.Tree α)) (d : α) (i : Nat) : α :=
  FastTable.lkc 32 d T i

theorem entriesT_ofChunks {α : Type} (A : List (List α)) : entriesT (FastTable.ofChunks A) = entries A := by
  funext d i
  unfold entriesT entries
  rw [FastTable.lkc_ofChunks]

/-- `jointKey` on the indexed joint table. -/
def jointKeyF : Nat → Nat → Nat := idAtT jointCornersT

theorem jointKeyF_eq : jointKeyF = jointKey := by
  unfold jointKeyF jointKey
  rw [jointCornersT_eq, idAtT_ofChunks]

def jointTestF (c : Nat) := decide (dA c<1750 ∧ dB c<1750) && (neutralRow jointKeyF c || exceptions.contains c)

noncomputable def jointChunkF (j : Nat) := (rpA.getD j []).all jointTestF

theorem jointChunkF_eq : jointChunkF = jointChunk := by
  funext j
  unfold jointChunkF jointChunk jointTestF jointTest
  rw [jointKeyF_eq]

/-- `matchIndices` on indexed tables. -/
def matchIndicesF (orig : FastTable.Tree (FastTable.Tree Tri3)) (proj : FastTable.Tree (FastTable.Tree Nat))
    (h : Nat) :=
  (List.range 3).all fun k => decide (idAtT orig h k=entriesT proj 0 (jointKeyF h k))

theorem matchIndices_eq_F (orig : List (List Tri3)) (proj : List (List Nat)) :
    matchIndices orig proj = matchIndicesF (FastTable.ofChunks orig) (FastTable.ofChunks proj) := by
  funext h
  unfold matchIndices matchIndicesF
  rw [idAtT_ofChunks, entriesT_ofChunks, jointKeyF_eq]

end ConvexUnfolding.SectionJ.Canonical.PureKeys

namespace ConvexUnfolding.SectionJ.Canonical.FloorRows

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionJ.Canonical.PureKeys

/-- `cached` from the indexed points and slot 9 corner tables. -/
def cachedF (h k : Nat) : IPt := entriesT pointsT (0,0) (idAtT WSlot9.cornersT h k)

theorem cachedF_eq : cachedF = cached := by
  funext h k
  unfold cachedF cached
  rw [pointsT_eq, WSlot9.cornersT_eq, entriesT_ofChunks, idAtT_ofChunks]

def floorCheckF (c : Nat) := decide (threshold≤raw cachedF c)

noncomputable def floorChunkF (j : Nat) := (rpA.getD j []).all floorCheckF

theorem floorChunkF_eq : floorChunkF = floorChunk := by
  funext j
  unfold floorChunkF floorChunk floorCheckF floorCheck
  rw [cachedF_eq]

end ConvexUnfolding.SectionJ.Canonical.FloorRows
