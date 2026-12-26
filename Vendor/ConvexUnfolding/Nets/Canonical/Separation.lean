module

public import ConvexUnfolding.Nets.Canonical.SepBatch0
public import ConvexUnfolding.Nets.Canonical.SepBatch1
public import ConvexUnfolding.Nets.Canonical.SepBatch2
public import ConvexUnfolding.Nets.Canonical.SepBatch3
public import ConvexUnfolding.Nets.Canonical.SepBatch4
public import ConvexUnfolding.Nets.Canonical.SepBatch5
public import ConvexUnfolding.Nets.Canonical.SepBatch6

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The complete canonical flat separation core

Generated from inherited fixed-layout literals.
All claimed facts are checked in the kernel or derived from checked data.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem candidates_indexed : candG = [candG.getD 0 (0, []), candG.getD 1 (0, []), candG.getD 2 (0, []), candG.getD 3 (0, []), candG.getD 4 (0, []), candG.getD 5 (0, []), candG.getD 6 (0, []), candG.getD 7 (0, []), candG.getD 8 (0, []), candG.getD 9 (0, []), candG.getD 10 (0, []), candG.getD 11 (0, []), candG.getD 12 (0, []), candG.getD 13 (0, []), candG.getD 14 (0, []), candG.getD 15 (0, []), candG.getD 16 (0, []), candG.getD 17 (0, []), candG.getD 18 (0, []), candG.getD 19 (0, []), candG.getD 20 (0, []), candG.getD 21 (0, []), candG.getD 22 (0, []), candG.getD 23 (0, []), candG.getD 24 (0, []), candG.getD 25 (0, []), candG.getD 26 (0, []), candG.getD 27 (0, []), candG.getD 28 (0, []), candG.getD 29 (0, []), candG.getD 30 (0, []), candG.getD 31 (0, []), candG.getD 32 (0, []), candG.getD 33 (0, []), candG.getD 34 (0, []), candG.getD 35 (0, []), candG.getD 36 (0, []), candG.getD 37 (0, []), candG.getD 38 (0, []), candG.getD 39 (0, []), candG.getD 40 (0, []), candG.getD 41 (0, []), candG.getD 42 (0, []), candG.getD 43 (0, []), candG.getD 44 (0, []), candG.getD 45 (0, []), candG.getD 46 (0, []), candG.getD 47 (0, []), candG.getD 48 (0, [])] := rfl

/-- Every noncandidate cross pair has a strict rational box gap. -/
theorem separation_core : SepCore := by
  unfold SepCore
  rw [candidates_indexed]
  simp only [List.all_cons, List.all_nil, separation0, separation1, separation2, separation3, separation4, separation5, separation6, separation7, separation8, separation9, separation10, separation11, separation12, separation13, separation14, separation15, separation16, separation17, separation18, separation19, separation20, separation21, separation22, separation23, separation24, separation25, separation26, separation27, separation28, separation29, separation30, separation31, separation32, separation33, separation34, separation35, separation36, separation37, separation38, separation39, separation40, separation41, separation42, separation43, separation44, separation45, separation46, separation47, separation48, Bool.and_true]

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.separation_core
