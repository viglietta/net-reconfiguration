module

public import ConvexUnfolding.Nets.Canonical.ContactMargin

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact index bounds of the inherited canonical contacts

This small check concerns only natural-number indices in the existing
contact list. It does not evaluate the nominal propagation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI

def contactIndexCheck (c : ContactCode) : Bool :=
  decide (c.1<1797) && decide (c.2.1<1797) &&
  c.2.2.2.all (fun a => decide (a.1<3) && decide (a.2.1<3) && decide (a.2.2.2.1<3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem contact_indices_checked : CanB.candFlat.all contactIndexCheck=true := by decide +kernel

theorem contact_face_bounds (c : ContactCode) (hc : c∈CanB.candFlat) :
    c.1<1797 ∧ c.2.1<1797 := by
  have h := List.all_eq_true.mp contact_indices_checked c hc
  simp only [contactIndexCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem contact_row_bounds (c : ContactCode) (hc : c∈CanB.candFlat)
    (a : RowCode) (ha : a∈c.2.2.2) : a.1<3 ∧ a.2.1<3 ∧ a.2.2.2.1<3 := by
  have h := List.all_eq_true.mp contact_indices_checked c hc
  simp only [contactIndexCheck,Bool.and_eq_true] at h
  have hh := List.all_eq_true.mp h.2 a ha
  simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hh

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.contact_face_bounds
#print axioms ConvexUnfolding.SectionJ.Canonical.contact_row_bounds
