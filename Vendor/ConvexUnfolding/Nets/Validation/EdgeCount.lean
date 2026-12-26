module

public import ConvexUnfolding.Input.GeometricDataValidity

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Edge count of an accepted mesh: `2·E = 3·F`

Module `ConvexUnfolding.Nets.Validation.EdgeCount`.

**What is proved.** `meshFromData_edge_count`: whenever the unchanged `meshFromData d`
returns a mesh `m`, `2 * m.edges.length = 3 * d.faces.length`. The proof double-counts the
literal edge occurrences (`edgeOccurrences`, three per face) against the deduplicated labels
(`unique`), using the inherited theorem that every computed edge label has exactly two
incident faces (`HullIncidenceComplete.incident_length_two`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget

/-- Double counting: the length of a list is the sum of the counts of the members of any
duplicate-free list containing all of its elements. -/
theorem length_eq_sum_count {α : Type} [BEq α] [LawfulBEq α] (D l : List α) (hD : D.Nodup)
    (hsub : ∀ e, e∈l → e∈D) : l.length=(D.map (fun e => l.count e)).sum := by
  induction D generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons a l => exact absurd (hsub a (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons d D ih =>
    have hnd := List.nodup_cons.mp hD
    have h1 : l.length=l.count d+(l.filter (fun a => decide ¬(a==d)=true)).length := by
      rw [List.length_eq_countP_add_countP (fun x => x==d),List.count_eq_countP,
        List.countP_eq_length_filter (l:=l) (p:=fun a => decide ¬(a==d)=true)]
    have h2 : ∀ e, e∈D → (l.filter (fun a => decide ¬(a==d)=true)).count e=l.count e := by
      intro e he
      apply List.count_filter
      simp only [beq_iff_eq,decide_eq_true_eq]
      intro h; subst h; exact hnd.1 he
    have h3 := ih (l.filter (fun a => decide ¬(a==d)=true)) hnd.2 (by
      intro e he
      obtain ⟨hel,hne⟩ := List.mem_filter.mp he
      simp only [beq_iff_eq,decide_eq_true_eq] at hne
      rcases List.mem_cons.mp (hsub e hel) with h | h
      · exact absurd h hne
      · exact h)
    rw [List.map_cons,List.sum_cons,h1,h3,List.map_congr_left h2]

theorem sum_map_two {α : Type} (D : List α) (f : α → Nat) (h : ∀ e, e∈D → f e=2) :
    (D.map f).sum=2*D.length := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    rw [List.map_cons,List.sum_cons,ih (fun e he => h e (List.mem_cons_of_mem _ he)),
      h a (List.mem_cons_self ..),List.length_cons]
    omega

theorem count_edgeOccurrences (fs : List FacetLabel) (e : EdgeLabel)
    (hs : ∀ f, f∈fs → f.a<f.b ∧ f.b<f.c) (he : e.1<e.2) :
    (edgeOccurrences fs).count e=fs.countP (fun f => containsVertex f e.1 && containsVertex f e.2) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf := hs f (List.mem_cons_self ..)
    have ih := ih (fun g hg => hs g (List.mem_cons_of_mem _ hg))
    have hocc : edgeOccurrences (f::fs)=[(f.a,f.b),(f.a,f.c),(f.b,f.c)]++edgeOccurrences fs := by
      simp only [edgeOccurrences,List.flatMap_cons]
    rw [hocc,List.count_append,ih,List.countP_cons]
    obtain ⟨x,y⟩ := e
    simp only at he
    simp only [List.count_cons,List.count_nil,containsVertex,beq_iff_eq,Prod.mk.injEq,
      Bool.and_eq_true,decide_eq_true_eq]
    split <;> split <;> split <;> split <;> omega

theorem filter_range_getD_length (fs : List FacetLabel) (P : FacetLabel → Bool) :
    ((List.range fs.length).filter (fun i => P (fs.getD i ⟨0,0,0⟩))).length=fs.countP P := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_map,List.countP_cons]
    have hc : (fun i => P ((f::fs).getD i ⟨0,0,0⟩)) ∘ Nat.succ = (fun i => P (fs.getD i ⟨0,0,0⟩)) := by
      funext i; simp only [Function.comp_apply,Nat.succ_eq_add_one,List.getD_cons_succ]
    rw [hc]
    have h0 : (f::fs).getD 0 ⟨0,0,0⟩=f := rfl
    rw [h0]
    by_cases hp : P f=true
    · simp only [hp,↓reduceIte,List.length_cons,List.length_map,ih]
    · simp only [hp,↓reduceIte,List.length_map,ih,Bool.false_eq_true]; omega

theorem incident_length_eq (fs : List FacetLabel) (e : EdgeLabel) :
    (incident fs e).length=fs.countP (fun f => containsVertex f e.1 && containsVertex f e.2) := by
  unfold incident
  exact filter_range_getD_length fs (fun f => containsVertex f e.1 && containsVertex f e.2)

/-- **Edge count.** Every mesh built by the unchanged `meshFromData` has `2·E = 3·F`. -/
theorem meshFromData_edge_count (d : Data) (m : MaskAdapter.Mesh) (h : meshFromData d=some m) :
    2*m.edges.length=3*d.faces.length := by
  obtain ⟨hscan,_,hmap,_⟩ := HullEdgeIncidence.meshFromData_decomposition d m h
  have hl := mapPartial_length _ _ _ hmap
  rw [hl]
  unfold edgeLabels
  rw [List.length_mergeSort]
  have hsorted : ∀ f, f∈faceLabels d → f.a<f.b ∧ f.b<f.c := by
    intro f hf
    have := (mem_candidates _ f).mp ((hullFacets_membership _ _ hscan f).mp hf).1
    exact ⟨this.1,this.2.1⟩
  have hocc : (edgeOccurrences (faceLabels d)).length=3*d.faces.length := by
    rw [edgeOccurrences_length]; simp [faceLabels]
  have hcount : ∀ e, e∈unique (edgeOccurrences (faceLabels d)) →
      (edgeOccurrences (faceLabels d)).count e=2 := by
    intro e he
    have he' : e∈edgeLabels (faceLabels d) := by unfold edgeLabels; exact List.mem_mergeSort.mpr he
    have hb := HullEdgeIncidence.edgeLabels_bounds _ _ hscan e he'
    rw [count_edgeOccurrences _ e hsorted hb.1,←incident_length_eq]
    exact HullIncidenceComplete.incident_length_two _ _ hscan e he'
  have hsum := length_eq_sum_count (unique (edgeOccurrences (faceLabels d)))
    (edgeOccurrences (faceLabels d)) (HullEdgeIncidence.unique_nodup _)
    (fun e he => (mem_unique e _).mpr he)
  rw [sum_map_two _ _ hcount] at hsum
  omega

end ConvexUnfolding.SectionI.Val
