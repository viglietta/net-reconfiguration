module

public import ConvexUnfolding.Nets.Tables.H1CurvatureData
public import ConvexUnfolding.Nets.Heights.Localise
public import ConvexUnfolding.Nets.PropW.Expansion

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The indices of each curvature star run through all incident template faces
in positive cyclic order. Exact face geometry and strictly interior curvature
intervals allow perturbing every template height independently.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.H1Cert (templateFaces)

def h1SpokePair (z : Nat) (f : Nat × Nat × Nat) : Nat × Nat :=
  if z == f.1 then (f.2.1,f.2.2)
  else if z == f.2.1 then (f.2.2,f.1)
  else (f.1,f.2.1)

def h1StarCycleCheck (z : Nat) : Bool :=
  let ids := h1StarIndices.getD z []
  let fs := h1Star z
  let around := fs.map (h1SpokePair z)
  !ids.isEmpty && decide ids.Nodup &&
    ids.all (fun i => decide (i < templateFaces.length)) &&
    (List.range templateFaces.length).all (fun i =>
      let f := templateFaces.getD i (0,0,0)
      ids.contains i == (z == f.1 || z == f.2.1 || z == f.2.2)) &&
    (cycPairs around).all (fun pp => pp.1.2 == pp.2.1) &&
    decide ((cycPairs fs).length ≤ 137)

def h1FaceBudget (f : Nat × Nat × Nat) : Bool :=
  let u := sub2 (h1TemplatePoint f.2.1) (h1TemplatePoint f.1)
  let v := sub2 (h1TemplatePoint f.2.2) (h1TemplatePoint f.1)
  decide (f.1 < 71) && decide (f.2.1 < 71) && decide (f.2.2 < 71) &&
    decide (n1 u ≤ 2) && decide (n1 v ≤ 2) && decide (0 < det2 u v) &&
    decide ((det2 u v)⁻¹.abs ≤ (2 : Rat)^336) &&
    decide (n1 (gradient h1TemplatePoint h1TemplateHeight f) ≤ 16)

def h1TightCheck (z : Nat) : Bool :=
  decide (h1CurvLower z + 1/(2:Rat)^1100 ≤ h1TemplateCurvature z) &&
  decide (h1TemplateCurvature z ≤ h1CurvUpper z - 1/(2:Rat)^1100)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem h1StarCycleChecks : (List.range' 3 68).all h1StarCycleCheck = true := by decide +kernel

theorem h1FaceBudgets : templateFaces.all h1FaceBudget = true := by decide +kernel

theorem h1_star_geometry (z : Nat) (hz : 3 ≤ z) (hz' : z < 71) :
    (∀ f ∈ h1Star z, f ∈ templateFaces) ∧ (cycPairs (h1Star z)).length ≤ 137 := by
  have hc := List.all_eq_true.mp h1StarCycleChecks z (List.mem_range'_1.mpr ⟨hz,by omega⟩)
  simp only [h1StarCycleCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨?_, hc.2⟩
  intro f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  have hi' := of_decide_eq_true (List.all_eq_true.mp hc.1.1.1.2 i hi)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact List.getElem_mem hi'

end ConvexUnfolding.SectionJ.Registered
