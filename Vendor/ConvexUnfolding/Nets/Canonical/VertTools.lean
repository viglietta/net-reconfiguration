module

public import ConvexUnfolding.Nets.Canonical.X1Layout

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Small certificates for lower-component vertex lists

Face cover proves one direction of vertex membership. An explicit incident-face
witness for each recorded vertex proves the other. These exact checks imply the
inherited `CanB.vertsCert`; no geometric correctness premise is introduced.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Ext

def lowerEntry (k : Nat) : List Nat × (Nat × Nat) × List Nat :=
  lowPrs.getD k ([], (0, 0), [])

def faceCovered (vs : List Nat) (q : Nat) : Bool :=
  (triList (faceF1 q)).all (fun v => vs.contains v)

/-- A recorded vertex and an incident face of its component. -/
def witnessValid (part : List Nat) (p : Nat × Nat) : Bool :=
  part.contains p.2 && (triList (faceF1 p.2)).contains p.1

theorem vertsCert_of_witnesses (t : List Nat × (Nat × Nat) × List Nat)
    (ws : List (Nat × Nat)) (hm : ws.map Prod.fst = t.2.2)
    (hs : sortedLt t.2.2 = true)
    (hf : t.1.all (faceCovered t.2.2) = true)
    (hw : ws.all (witnessValid t.1) = true) : vertsCert t = true := by
  unfold vertsCert
  rw [hs]
  simp only [Bool.true_and, Bool.and_eq_true]
  constructor
  · rw [List.all_flatMap]
    exact hf
  · apply List.all_eq_true.mpr
    intro v hv
    have hv' : v ∈ ws.map Prod.fst := by rw [hm]; exact hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv'
    have hc := List.all_eq_true.mp hw p hp
    change (t.1.contains p.2 && (triList (faceF1 p.2)).contains p.1) = true at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hpart, hcorner⟩ := hc
    apply List.contains_iff_mem.mpr
    exact List.mem_flatMap.mpr
      ⟨p.2, List.contains_iff_mem.mp hpart, List.contains_iff_mem.mp hcorner⟩

theorem lower_entries : lowPrs =
    [lowerEntry 0, lowerEntry 1, lowerEntry 2, lowerEntry 3, lowerEntry 4, lowerEntry 5] := rfl

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.vertsCert_of_witnesses
