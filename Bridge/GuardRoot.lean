import Bridge.GuardTree

namespace Bridge.GuardRoot
open ConvexUnfolding MaskAdapter MaskPermutation SectionI
open BinaryTarget (Data faceLabels FacetLabel)
open SectionI.Fib.CT SectionI.Fib.RT SectionJ.Labels
open GuardTree
noncomputable section
set_option maxHeartbeats 500000

variable {D : Data} {M : Mesh} {mask flags : List Bool}
  (registered : RegisteredPatch.Body D M flags id)
  (route : RouteValid M mask (traversal M mask))

include registered

theorem ordered : (faceLabels D).Pairwise FacetOrder.Lex := by
  obtain ⟨hull,_,_,_⟩ := HullEdgeIncidence.meshFromData_decomposition D M registered.mesh
  unfold BinaryTarget.hullFacets at hull
  split at hull
  · dsimp only at hull
    split at hull
    · rw [← Option.some.inj hull]
      exact FacetOrder.filtered_candidates_pairwise _ _
    · contradiction
  · contradiction

theorem stored :
    GuardOrder.label D 0 0 = 0 ∧ GuardOrder.label D 0 1 = 1 := by
  let z := (Column.build flags).last
  have hz : 3 ≤ z := (Column.built flags).2.1
  have mem : (⟨0,1,z⟩ : FacetLabel) ∈ faceLabels D := by
    rw [← Val.sortLabel_eq 0 1 z 0 1 z (by decide) (by omega) (.inl ⟨rfl,rfl,rfl⟩)]
    exact registered.labelled (Column.built flags).2.2.2
  have order := ordered registered
  change ((faceLabels D).getD 0 ⟨0,0,0⟩).a = 0 ∧ ((faceLabels D).getD 0 ⟨0,0,0⟩).b = 1
  cases hs : faceLabels D with
  | nil => rw [hs] at mem; contradiction
  | cons a as =>
    rw [hs] at mem order
    change a.a = 0 ∧ a.b = 1
    have ab := PropW.BodyView.facets_strict D M registered.mesh a (by rw [hs]; simp)
    rcases List.mem_cons.mp mem with eq|tail
    · rw [←eq]; exact ⟨rfl,rfl⟩
    · have h := (List.pairwise_cons.mp order).1 _ tail
      simp only [FacetOrder.Lex] at h
      omega

include route in
theorem labels : labs D M mask 0 0 = 0 ∧ labs D M mask 0 1 = 1 := by
  have root := route.2.2.2.1
  have ord := route.2.2.2.2.1
  have visit := (route.2.2.2.2.2.2.1 0 route.2.2.1).2
  rw [root] at visit
  have bound : 0 < M.faces.length := route.2.1 ▸ route.2.2.1
  have eq (k : Fin 3) : labs D M mask 0 k = GuardOrder.label D 0 k := by
    have h := GuardTree.name registered.mesh route 0 bound k
    dsimp only at h
    rw [visit,ord] at h
    rcases fin3_cases k with rfl|rfl|rfl <;> exact h
  rw [eq,eq]
  exact stored registered

end
end Bridge.GuardRoot
