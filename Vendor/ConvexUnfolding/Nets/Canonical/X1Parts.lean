module

public import ConvexUnfolding.Nets.Exterior.CrossAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, item 3 (first pieces): box separation and first-order acceptance

Proved here:

* `classify_box_x`, `classify_box_y`: a positive bounding-box gap on either axis makes
  `classifyPair aa bb = .disjoint` (the first branch of Python `classify_pair`); this is the
  separation core's elementary step (84,577 of the 85,652 cross pairs of `e0` are strictly
  disjoint at the reference);
* `accept_disjoint`, `accept_point`, `accept_edge`: `acceptFirstOrder` from row signs (a shared
  point needs nonzero rows and one positive row; a shared edge needs every row positive);

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

theorem classify_box_x (aa bb : List Q2)
    (h : 0<max (minL (bb.map Prod.fst)-maxL (aa.map Prod.fst)) (minL (aa.map Prod.fst)-maxL (bb.map Prod.fst))) :
    classifyPair aa bb=.disjoint := by
  unfold classifyPair
  simp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl h))]

theorem classify_box_y (aa bb : List Q2)
    (h : 0<max (minL (bb.map Prod.snd)-maxL (aa.map Prod.snd)) (minL (aa.map Prod.snd)-maxL (bb.map Prod.snd))) :
    classifyPair aa bb=.disjoint := by
  unfold classifyPair
  simp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr h))]

theorem accept_disjoint (val : Row → Rat) : acceptFirstOrder .disjoint val=true := rfl

theorem accept_point (rows : List Row) (val : Row → Rat) (hnz : ∀ r, r∈rows → val r≠0)
    (hpos : ∃ r, r∈rows ∧ 0<val r) : acceptFirstOrder (.point rows) val=true := by
  unfold acceptFirstOrder
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, ne_eq]
  exact ⟨fun r hr => hnz r hr, hpos⟩

theorem accept_edge (rows : List Row) (val : Row → Rat) (hpos : ∀ r, r∈rows → 0<val r) :
    acceptFirstOrder (.edge rows) val=true := by
  unfold acceptFirstOrder
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ne_eq]
  exact ⟨fun r hr => Rat.ne_of_gt (hpos r hr), hpos⟩

end ConvexUnfolding.SectionI.CanB
