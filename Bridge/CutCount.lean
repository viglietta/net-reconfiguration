import Bridge.CutSites

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib
open SectionH.CountingExterior.ExteriorMesh
open SingleCut Bridge.Crossings
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 15000
open SectionH.CountingExterior.ExteriorMeshData SectionK.Saturation
open ExteriorFrame
variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
variable {c : Nat}
def cutRows (mask : List Bool) (xs : List Nat) :=
  xs.filter fun i => !(mask.getD (reg.join.edge i) false)

abbrev active (mask : List Bool) (c : Nat) := cutRows reg mask (localIds c)

theorem cuts_iff {xs : List Nat} {i : Nat} :
    i ∈ cutRows reg mask xs ↔ i ∈ xs ∧ mask.getD (reg.join.edge i) false = false := by
  simp [cutRows]

theorem count_both (mask : List Bool) (xs : List Nat) :
    (cutRows reg mask xs).length + (Regions.live mask (xs.map reg.join.edge)).length = xs.length := by
  unfold cutRows Regions.live
  induction xs with
  | nil => rfl
  | cons i is ih =>
    cases h : mask.getD (reg.join.edge i) false <;>
      simp only [List.filter_cons,List.map_cons,h,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_true,ite_false,List.length_cons] <;> omega

private theorem pieces (hc : c < 3) :
    block c ∈ guardIds ∧ base c ∈ baselineIds ∧
    (block c).length = 204 ∧ (base c).length = 3 := by
  have : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases this with rfl|rfl|rfl <;> decide +kernel

theorem counts (locked : (frameOf reg).Locked mask) (hc : c < 3) :
    (active reg mask c).length = 70 ∧ (cutRows reg mask (base c)).length = 1 := by
  obtain ⟨g,b,l,t⟩ := pieces hc
  rw [← guardIds_windows,List.mem_map] at g
  rw [← baselineIds_windows,List.mem_map] at b
  obtain ⟨w,hw,e⟩ := g
  obtain ⟨v,hv,o⟩ := b
  have x := locked.guards (region reg.join.face reg.join.edge w)
    (List.mem_map_of_mem hw)
  have y := locked.bases (region reg.join.face reg.join.edge v)
    (List.mem_map_of_mem hv)
  change (Regions.live mask ((windowIds w).map reg.join.edge)).length = 135 at x
  change (Regions.live mask ((windowIds v).map reg.join.edge)).length = 2 at y
  rw [e] at x
  rw [o] at y
  have d1 := count_both reg mask (block c)
  have d2 := count_both reg mask (base c)
  have eq : active reg mask c = cutRows reg mask (block c) ++ cutRows reg mask (base c) :=
    List.filter_append _ _
  rw [eq,List.length_append]
  omega

private theorem fixed_facts (hc : c < 3) :
    c ≠ L43.baseOf c ∧
    ((sites c).all fun a => decide (a = c ∨ 10 ≤ a ∧ a < 217)) = true ∧
    ((block c).all fun i => let e := pairAt i
      decide (e.1 ≠ L43.baseOf c ∧ e.2 ≠ L43.baseOf c ∧ e.2 ≠ c ∧
        (e.1 = c → e.2 ∈ G4.candidates c))) = true ∧
    ((base c).all fun i => let e := pairAt i
      decide (e.1 ≠ L43.baseOf c ∧ e.2 = L43.baseOf c)) = true := by
  have : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases this with rfl|rfl|rfl <;> decide +kernel

theorem nodes (hc : c < 3) (v : Nat) (h : v ∈ sites c) : node c v := by
  unfold node
  exact of_decide_eq_true (List.all_eq_true.mp (fixed_facts hc).2.1 _ h)

theorem seed (locked : (frameOf reg).Locked mask) (hc : c < 3) :
    ∃ B, Supported (sites c) B ∧ B c = true ∧
    ∀ i ∈ active reg mask c, entry E0 B i = true →
      (E0 i).1 = c ∧ (E0 i).2 ∈ G4.candidates c := by
  obtain ⟨v,eq⟩ := List.length_eq_one_iff.mp (counts reg locked hc).2
  let B := fun a => decide (a=c ∨ a=L43.baseOf c ∧ (E0 v).1=c)
  refine ⟨B,?_,by simp [B],?_⟩
  · intro a notin
    simp only [sites,List.mem_cons] at notin
    simp only [B,decide_eq_false_iff_not]
    grind only
  intro i hi e
  have inSet := (cuts_iff reg).mp hi
  simp only [localIds,List.mem_append] at inSet
  obtain ⟨n,_,g,b⟩ := fixed_facts hc
  rcases inSet.1 with h|h
  · have x := of_decide_eq_true (List.all_eq_true.mp g i h)
    simp only [pair_eq] at x
    unfold entry B at e
    have first : (E0 i).1 = c := by
      apply Classical.byContradiction
      intro neq
      simp [neq,x.1,x.2.1,x.2.2.1] at e
    exact ⟨first,x.2.2.2 first⟩
  · have x := of_decide_eq_true (List.all_eq_true.mp b i h)
    simp only [pair_eq] at x
    have hit := (cuts_iff reg (xs:=base c)).mpr ⟨h,inSet.2⟩
    rw [eq,List.mem_singleton] at hit
    subst i
    simp [entry,B,x.1,x.2,Ne.symm n] at e

end
end Bridge.Chain.Cuts.FanPath
