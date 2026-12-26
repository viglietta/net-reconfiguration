module

public import ConvexUnfolding.Nets.Canonical.Verts0
public import ConvexUnfolding.Nets.Canonical.Verts1
public import ConvexUnfolding.Nets.Canonical.Verts2
public import ConvexUnfolding.Nets.Canonical.Verts3
public import ConvexUnfolding.Nets.Canonical.Verts4
public import ConvexUnfolding.Nets.Canonical.Verts5

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# All six canonical lower-component vertex lists

The six finite certificates discharge the inherited `CanB.VertsOK` hypothesis.
Consequently the inherited equality between EXT's layout and `layoutV` is
unconditional. Triangle-coordinate identification and the remaining analytic
X1 premises are separate obligations.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI

/-- Every recorded lower-tree vertex list is sorted and has exactly its corners. -/
theorem verts_ok : CanB.VertsOK := by
  unfold CanB.VertsOK
  rw [lower_entries]
  simp only [List.all_cons, List.all_nil, Lower0.cert, Lower1.cert, Lower2.cert,
    Lower3.cert, Lower4.cert, Lower5.cert, Bool.and_true]

/-- EXT's reflected layout equals its fast form for every footprint. -/
theorem layout_e0 (P : Nat → Ext.Q2) :
    Ext.layoutOf P 1 CanB.e0 = CanB.layoutV P :=
  CanB.layoutOf_eqV verts_ok P

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.verts_ok
#print axioms ConvexUnfolding.SectionJ.Canonical.layout_e0
