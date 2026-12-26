module

public import ConvexUnfolding.Nets.Exterior.DecodePython
public import ConvexUnfolding.Nets.Exterior.CrossAssembly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The rim constraint on the lower face incident to edge (7,8)

Selecting the first incident rim prevents this particular triangle from
being reflected in rim five, for any component containing the triangle.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorGrid

open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData

theorem fourth_lower_face (N : Nat) : lowerRim N 4=1256 := by
  rw [lowerRim_eq N 4 (by decide)]
  have h := congrArg (fun fs : List Nat => fs.getD 4 0) rimLower_map
  change lowerRim 1 4=1256 at h
  exact h

theorem first_rim_constraint (N : Nat) (part : List Nat) (hp : 1256∈part) :
    ∃ j, j<5 ∧ partRim N part=rimEdge j := by
  unfold partRim
  cases h : (List.range 6).find? (fun a => part.contains (lowerRim N a)) with
  | none => exact ⟨0,by decide,rfl⟩
  | some j =>
    have hall := (List.find?_range_eq_some.mp h).2.2
    have hmem : part.contains (lowerRim N 4)=true := by
      rw [fourth_lower_face]
      exact List.contains_iff_mem.mpr hp
    have hj : j<5 := by
      apply Classical.byContradiction
      intro hn
      have hh := hall 4 (by omega)
      simp only [hmem,Bool.not_true,Bool.false_eq_true] at hh
    exact ⟨j,hj,rfl⟩

#print axioms first_rim_constraint
end ConvexUnfolding.SectionK.ExteriorGrid
