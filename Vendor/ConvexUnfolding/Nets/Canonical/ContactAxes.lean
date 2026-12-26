module

public import ConvexUnfolding.Nets.Canonical.GeometryBounds
public import ConvexUnfolding.Nets.Canonical.ContactBounds
public import ConvexUnfolding.Nets.Canonical.ContactMargin

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Bounds for the literal canonical contact axes

The existing row owner and corner indices select one checked canonical edge.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open Perturb

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem contact_axis_bound (c : ContactCode) (hc : c∈CanB.candFlat)
    (a : RowCode) (ha : a∈c.2.2.2) : n1 (contactRow c a).2.2≤geometryBudget := by
  let q := if a.2.2.1=0 then c.2.1 else c.1
  let k := a.2.2.2.1
  let sg : Rat := if a.2.2.2.2 then 1 else -1
  have hf := contact_face_bounds c hc
  have hk := (contact_row_bounds c hc a ha).2.2
  have hq : q<1797 := by
    dsimp only [q]
    split
    · exact hf.2
    · exact hf.1
  have hs : sg.abs=1 := by
    dsimp only [sg]
    cases a.2.2.2.2 <;> decide +kernel
  have he : (contactRow c a).2.2=scale2 sg (canonicalEdge q k ((k+1)%3)) := by
    by_cases ho : a.2.2.1=0 <;>
      simp only [contactRow,CanB.rowOf,q,k,sg,canonicalEdge,canonicalPoint,ho,ite_true,ite_false]
  rw [he]
  have hb := (geometryCheck_edge q (geometry_checked q hq) k ((k+1)%3) hk
    (Nat.mod_lt _ (by decide))).1
  have hn := n1_scale2 sg (canonicalEdge q k ((k+1)%3))
  rw [hs,Rat.one_mul] at hn
  exact Rat.le_trans hn hb

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.contact_axis_bound
