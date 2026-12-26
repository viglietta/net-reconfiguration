module

public import ConvexUnfolding.Nets.TheoremT.ExteriorExtremalAxis
public import ConvexUnfolding.Nets.TheoremT.ExteriorTightAxes

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A positive support row on an incident triangle edge
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK

def rayList (s t : Triangle Rat) (p : Q2) : List Q2 :=
  ((corners3 s).map (fun x => sub2 p x))++((corners3 t).map (fun x => sub2 x p))

theorem ray_inequalities (s t : Triangle Rat) (p d : Q2) (hp : p∈corners3 s ∧ p∈corners3 t) :
    SupportsDir s t d ↔ ∀ u∈rayList s t p, 0≤det2 d u := by
  constructor
  · intro h u hu
    rcases List.mem_append.mp hu with h1|h1
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h1; exact h z hz p hp.2
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h1; exact h p hp.1 z hz
  · intro h a ha b hb
    have h1 := h _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    have h2 := h _ (List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
    unfold det2 sub2 at *; grind

theorem ray_nonparallel (s t : Triangle Rat) (hs : Counterclockwise s)
    (p U d : Q2) (h : 0<det2 d U) : ∃u∈rayList s t p, det2 U u≠0 := by
  apply Classical.byContradiction
  intro hn
  have all (x : Q2) (hx : x∈corners3 s) : det2 U (sub2 p x)=0 :=
    Classical.byContradiction (fun h => hn ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩),h⟩)
  have eq (x : Q2) (hx : x∈corners3 s) : projection (-U.2) U.1 x=projection (-U.2) U.1 p := by
    have he := all x hx
    unfold projection det2 sub2 at *; grind
  have hab := (eq s.a (by simp [corners3])).trans (eq s.b (by simp [corners3])).symm
  have hac := (eq s.a (by simp [corners3])).trans (eq s.c (by simp [corners3])).symm
  have hn : -U.2≠0 ∨ U.1≠0 := by
    by_cases h0 : -U.2=0
    · apply Or.inr
      intro h1
      have h2 : U.2=0 := by grind
      unfold det2 at h
      rw [h1,h2] at h
      grind
    · exact Or.inl h0
  exact (Rat.ne_of_gt hs) (projection_parallel _ _ hn _ _ _ _ hab hac)

theorem positive_incident_axis (s t : Triangle Rat) (hs : Counterclockwise s) (p d U : Q2)
    (hp : p∈corners3 s ∧ p∈corners3 t) (hD : SupportsDir s t d) (h : 0<det2 d U) :
    ∃ z sg, (z∈corners3 s ∨ z∈corners3 t) ∧ z≠p ∧ (sg=1 ∨ sg= -1) ∧
      SupportsDir s t (scale2 sg (sub2 z p)) ∧ 0<det2 (scale2 sg (sub2 z p)) U := by
  obtain ⟨u,hu,sg,hsg,hpos,hsup⟩ := positive_boundary_direction (rayList s t p) d U h
    ((ray_inequalities s t p d hp).mp hD) (ray_nonparallel s t hs p U d h)
  have sup := (ray_inequalities s t p (scale2 sg u) hp).mpr hsup
  rcases List.mem_append.mp hu with hh|hh
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh
    have hn : z≠p := by intro eq; rw [eq] at hpos; unfold det2 scale2 sub2 at hpos; grind
    have he : scale2 (-sg) (sub2 z p)=scale2 sg (sub2 p z) := by apply Prod.ext <;> unfold scale2 sub2 <;> grind
    refine ⟨z,-sg,Or.inl hz,hn,?_,he ▸ sup,he ▸ hpos⟩
    rcases hsg with rfl|rfl <;> simp
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh
    have hn : z≠p := by intro eq; rw [eq] at hpos; unfold det2 scale2 sub2 at hpos; grind
    exact ⟨z,sg,Or.inr hz,hn,hsg,sup,hpos⟩

#print axioms positive_incident_axis
end ConvexUnfolding.SectionK.ExteriorSAT
