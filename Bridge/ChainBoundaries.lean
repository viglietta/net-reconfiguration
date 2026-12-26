import Bridge.ChainSpokeRoute

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter
open Patch ColumnFaces SingleCut Plan
noncomputable section
variable {ι : Type} {d : Problem ι} {p q : Nat} {t : Table}

theorem here_iff {v : Nat} : Here d v ↔ 3 ≤ v ∧ v < 3 + Padded.count d := by
  constructor
  · rintro ⟨u,h,rfl⟩
    have a : Sequence.num d u ≠ 0 := by
      intro e
      have eq := Sequence.inject d (e.trans (Sequence.left d).symm)
      subst u
      exact (List.nodup_cons.mp (Sequence.full d)).1 (List.mem_cons_of_mem _ h)
    have b : Sequence.num d u ≠ 1 := by
      intro e
      have eq := Sequence.inject d (e.trans (Sequence.right d).symm)
      subst u
      exact (List.nodup_cons.mp (List.nodup_cons.mp (Sequence.full d)).2).1 h
    have c := Sequence.skip d u
    exact ⟨by omega,Sequence.bound d u⟩
  · rintro ⟨low,hi⟩
    obtain ⟨u,hu⟩ := Sequence.cover d v hi (by omega)
    refine ⟨u,?_,hu⟩
    rcases List.mem_cons.mp (Sequence.listed d u) with rfl|m
    · rw [Sequence.left] at hu; omega
    rcases List.mem_cons.mp m with rfl|m
    · rw [Sequence.right] at hu; omega
    exact m

private theorem in_list {v : Padded.Point d} (idx : Indexed d p q v) :
    v ∈ Sequence.order d := by
  classical
  apply Classical.byContradiction
  intro off
  have no : v ∉ column d := fun h => off (List.mem_filter.mp h).1
  have last : index d v = (column d).length := by
    unfold index
    exact Nat.le_antisymm List.idxOf_le_length
      (Nat.le_of_not_gt (fun e => no (List.idxOf_lt_length_iff.mp e)))
  have empty : regular (window d p q v) = [] := by
    have s : (window d p q v).length = 1 := by
      rw [window,List.length_drop,line_length,last]
      omega
    generalize window d p q v = w at s ⊢
    cases w with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        simp only [List.length_cons] at s
        omega
  obtain ⟨ts,_,inc,_,_,eq⟩ := idx
  rcases List.mem_cons.mp (Sequence.listed d v) with rfl|right
  · have h : (2,0,3) ∈ ts := (inc _).mp ⟨by simp [faces],.inr (.inl (Sequence.left d))⟩
    change _ = regular (window d p q .left) at eq
    rw [empty,List.map_eq_nil_iff] at eq
    rw [eq] at h
    contradiction
  rcases List.mem_cons.mp right with rfl|m
  · have h : (1,2,3) ∈ ts := (inc _).mp ⟨by simp [faces],.inl (Sequence.right d)⟩
    change _ = regular (window d p q .right) at eq
    rw [empty,List.map_eq_nil_iff] at eq
    rw [eq] at h
    contradiction
  exact off m

theorem outside_neighbors {i : Nat} (h : ¬ Here d i) :
    ns d p q t i = t.external i := by
  classical
  have off : ¬ ∃ v, Sequence.num d v = i ∧ Indexed d p q v := by
    rintro ⟨v,e,idx⟩
    exact h ⟨v,in_list idx,e⟩
  rw [ns,neighbors,dite_eq_right off]

theorem fixed_outside (d : Problem ι) (i : Nat) : ¬ Here d (fixed d i) := by
  rw [here_iff,fixed_value]
  split <;> omega

theorem outside_lookup (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool) {i j : Nat}
    (h : 3+Padded.count d ≤ i ∨ 3+Padded.count d ≤ j) :
    lf d D M mask t i j = t.fallback i j := by
  classical
  have off : ¬ ∃ f ∈ faces (Sequence.flags d), dart f i j := by
    rintro ⟨f,hf,e⟩
    obtain ⟨a,b⟩ := endpoints e
    have hi := (coherent _).below f ((face_iff _ _).mp hf) i a
    have hj := (coherent _).below f ((face_iff _ _).mp hf) j b
    rw [Column.size] at hi hj
    have := Sequence.flags_count d
    omega
  rw [lf,lookup,dite_eq_right off]

end
end Bridge.Chain.Cuts
