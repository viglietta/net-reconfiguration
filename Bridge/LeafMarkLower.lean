import Bridge.LeafMarkGate

namespace Bridge.Leaf
open SingleCut SingleCut.Marked
variable {ι : Type} [DecidableEq ι] {F : CNF ι} {m : Lit ι}
    {d : Problem (Sum ι Bool)} {u v : Sum ι Bool → Bool} {n : Nat}

abbrev Original (F : CNF ι) := Walk (Flip (models F)) (price F)

theorem Original.back {x y : ι → Bool} (h : Original F x y n) :
    Original F y x n := by
  induction h with
  | refl => exact .refl _
  | @step x y z k e _ ih =>
    rw [Nat.add_comm, price_reverse e]
    obtain ⟨hx,hy,i,ne,same⟩ := e
    exact ih.trans (.single ⟨hy,hx,i,ne.symm,fun j hj => (same j hj).symm⟩)

omit [DecidableEq ι] in
theorem to_extended (gateEq : d.cnf = gate F m) (hu : models d.cnf u) :
    extended (models F) (fun x => x m.1 = m.2) u := by
  rwa [gateEq,models_gate] at hu

private theorem project_one (gateEq : d.cnf = gate F m)
    (e : Flip (models d.cnf) u v) :
    ∃ k, Original F (data u) (data v) k ∧ k + tax m u v ≤ cost d u v := by
  obtain ⟨a,b,z,diff,same⟩ := e
  rw [cost_eq_charge d a b diff same, gateEq]
  cases z with
  | inl i =>
    have h : ∀ j, j ≠ i → data u j = data v j :=
      fun j hj => same (.inl j) (by simpa using hj)
    have ne : data u i ≠ data v i := diff
    refine ⟨_, Walk.single ⟨(to_extended gateEq a).1,(to_extended gateEq b).1,i,ne,h⟩, ?_⟩
    rw [price_flip ne h, gate_charge_old]
    have f := same (.inr false) (by simp)
    have g := same (.inr true) (by simp)
    by_cases eq : i = m.1
    · subst i
      simp [tax,toll,f,g,ne]
    · simp [tax,toll,f,g,eq,h _ (Ne.symm eq)]
  | inr i =>
    have h : data u = data v := funext fun j => same (.inl j) (by simp)
    rw [gate_charge_new, h]
    refine ⟨0,.refl _,?_⟩
    cases i
    · have f := same (.inr true) (by simp)
      simp [tax,toll,h,f,diff]
    · have f := same (.inr false) (by simp)
      simp [tax,toll,h,f,diff]

theorem project_original (gateEq : d.cnf = gate F m) (p : Flips d u v n) :
    ∃ k, Original F (data u) (data v) k ∧ k + tax m u v ≤ n := by
  induction p with
  | refl => exact ⟨0,.refl _,by simp [tax,toll]⟩
  | @step a b c l e _ ih =>
    obtain ⟨k,r,h⟩ := project_one gateEq e
    obtain ⟨j,s,g⟩ := ih
    have t := tax_triangle m a b c
    exact ⟨_,r.trans s,by omega⟩

omit [DecidableEq ι] in
private theorem split_passage (gateEq : d.cnf = gate F m) (p : Flips d u v n)
    (hu : u (.inr true) = false) (hv : v (.inr true) = true) :
    ∃ z i j, Flips d u z i ∧ Flips d z v j ∧ i + j = n ∧
      z (.inr false) = false ∧ z (.inr true) = true ∧ data z m.1 = m.2 := by
  induction p with
  | refl => simp [hu] at hv
  | @step a b c l e tail ih =>
    cases hb : b (.inr true) with
    | false =>
      obtain ⟨z,i,j,left,right,eq,rest⟩ := ih hb hv
      exact ⟨z,_,j,.step e left,right,by omega,rest⟩
    | true =>
      refine ⟨b,_,l,.single e,tail,rfl,?_,hb,?_⟩
      · obtain ⟨ga,_,i,_,same⟩ := e
        have old : a (.inr false) = false := by
          simpa [hu] using (to_extended gateEq ga).2.1
        have ne : Sum.inr false ≠ i := by
          intro eq
          subst i
          have := same (.inr true) (by simp)
          simp [hu,hb] at this
        exact (same _ ne).symm.trans old
      · rw [gateEq,models_gate] at e
        exact switch_forces_mark e hu hb

theorem marked_lower (gateEq : d.cnf = gate F m) {x : ι → Bool}
    (start : x m.1 ≠ m.2)
    (p : Flips d (pack x false false) (pack x true true) n) :
    ∃ y k, Original F x y k ∧ y m.1 = m.2 ∧ 2*k + 18 ≤ n := by
  obtain ⟨z,i,j,p,q,eq,a,b,hit⟩ := split_passage gateEq p rfl rfl
  obtain ⟨k,h,le⟩ := project_original gateEq p
  obtain ⟨l,g,le'⟩ := project_original gateEq q
  simp [tax,pack,toll,a,b,hit,start,start.symm] at le le'
  by_cases small : k ≤ l
  · exact ⟨_,_,h,hit,by omega⟩
  · exact ⟨_,_,Original.back g,hit,by omega⟩

end Bridge.Leaf
