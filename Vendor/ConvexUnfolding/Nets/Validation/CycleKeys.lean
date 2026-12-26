module

public import ConvexUnfolding.Nets.Validation.CycleData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (C) data: the required face keys, materialised

Module `ConvexUnfolding.Nets.Validation.CycleKeys`. One kernel check: `reqKeys_eq`, which says
the keys of all cycle and path triangles equal the literal `reqKeysLit`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

theorem reqKeys_eq : reqKeys=reqKeysLit := by decide +kernel

end ConvexUnfolding.SectionI.Val
