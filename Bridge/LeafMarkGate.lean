import Bridge.LeafMarkCount

namespace Bridge.Leaf
open SingleCut SingleCut.Marked
variable {ι : Type} [DecidableEq ι] {F : CNF ι} {m : Lit ι}

noncomputable def price (F : CNF ι) (x y : ι → Bool) : Nat := by
  classical
  exact if h : ∃ i, x i ≠ y i then charge F (Classical.choose h) else 0

theorem price_flip {x y : ι → Bool} {i : ι} (diff : x i ≠ y i)
    (same : ∀ j, j ≠ i → x j = y j) : price F x y = charge F i := by
  have h : ∃ i, x i ≠ y i := ⟨i, diff⟩
  have eq : Classical.choose h = i := by
    apply Classical.byContradiction
    intro neq
    exact Classical.choose_spec h (same _ neq)
  unfold price
  rw [dite_eq_left h, eq]

theorem price_reverse {x y : ι → Bool} (e : Flip (models F) x y) :
    price F x y = price F y x := by
  obtain ⟨_,_,i,h,same⟩ := e
  rw [price_flip h same, price_flip h.symm (fun j hj => (same j hj).symm)]

private theorem old (C : Clause ι) (i : ι) :
    imbalance (.inl i) (C.map oldLiteral) = imbalance i C := by
  simp [imbalance,occ,List.countP_map, Function.comp_def, oldLiteral]

private theorem fresh (C : Clause ι) (b : Bool) :
    imbalance (.inr b) (C.map oldLiteral) = 0 := by
  simp [imbalance,occ,List.countP_map,Function.comp_def,oldLiteral]

theorem gate_charge_old (F : CNF ι) (m : Lit ι) (i : ι) :
    charge (gate F m) (.inl i) = charge F i + if i = m.1 then 1 else 0 := by
  have h : (F.map (List.map oldLiteral)).map (imbalance (.inl i)) = F.map (imbalance i) := by
    rw [List.map_map]
    exact List.map_congr_left fun C _ => old C i
  unfold charge gate
  rw [List.map_cons, List.map_cons, h]
  obtain ⟨k,b⟩ := m
  cases b <;> by_cases e : k = i <;> simp [imbalance,occ,oldLiteral,e, Ne.symm, eq_comm] <;> omega

theorem gate_charge_new (F : CNF ι) (m : Lit ι) (b : Bool) :
    charge (gate F m) (.inr b) = 8 := by
  have z : ((F.map (List.map oldLiteral)).map (imbalance (.inr b))).sum = 0 := by
    induction F with
    | nil => rfl
    | cons C F ih => rw [List.map_cons,List.map_cons,List.sum_cons,fresh,ih]
  unfold charge gate
  rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, z]
  cases b <;> simp [imbalance,occ,oldLiteral]

def toll (a b : Bool) := if a = b then 0 else 1

def tax (m : Lit ι) (u v : Sum ι Bool → Bool) : Nat :=
  toll (data u m.1) (data v m.1) + 8 * toll (u (.inr false)) (v (.inr false)) +
    8 * toll (u (.inr true)) (v (.inr true))

omit [DecidableEq ι] in
theorem tax_triangle (m : Lit ι) (u v w : Sum ι Bool → Bool) :
    tax m u w ≤ tax m u v + tax m v w := by
  have t (a b c : Bool) : toll a c ≤ toll a b + toll b c := by
    cases a <;> cases b <;> cases c <;> decide
  have x := t (data u m.1) (data v m.1) (data w m.1)
  have y := t (u (.inr false)) (v (.inr false)) (w (.inr false))
  have z := t (u (.inr true)) (v (.inr true)) (w (.inr true))
  unfold tax
  omega

end Bridge.Leaf
