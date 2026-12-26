import Bridge.LeafCost

namespace Bridge.Metric
open SingleCut SingleCut.Marked

variable {ι V : Type} {d : Problem ι} {m : Nat} {b : Body d V m}

structure Reading (b : Body d V m) (s : b.Valid) (x : ι → Bool) : Prop where
  legal : models d.cnf x
  code : b.patch.Code s x
  partner : ∀ l, b.side s.val (b.Q l) ↔ ¬b.side s.val (b.P l)
  extra : ∀ l, ¬b.side s.val (b.Y l)
  slots : ∃ u : Slots.Item d.cnf → Bool, Slots.selected u = Slots.selected (d.switches x) ∧
    ∀ j, b.side s.val (b.ordinary j) ↔ u j = true

private theorem exactSplit (h : b.Design) (owns : V → Prop) :
    ∃ j : Slots.Item d.cnf → Bool, (∀ i, owns (b.ordinary i) ↔ j i = true) ∧
    mass b.items b.w owns =
      b.scale * (SingleCut.Column.raw d.hardware (fun l => owns (b.P l))
        (fun l => owns (b.Q l)) + Slots.selected j) := by
  classical
  refine ⟨fun i => decide (owns (b.ordinary i)),fun i => by simp, ?_⟩
  rw [Body.items, Inventory.items, Inventory.append, Inventory.append, Nat.mul_add]
  congr 1
  · unfold mass SingleCut.Column.raw
    change ((d.labels.map b.P).map _).sum + ((d.labels.map b.Q).map _).sum =
      b.scale * (d.labels.map fun l => (if owns (b.P l) then d.B else 0) +
        (if owns (b.Q l) then d.B - d.weight l else 0)).sum
    induction d.labels with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, h.wp, h.wq, Nat.mul_add] at ih ⊢
      by_cases pa : owns (b.P a) <;> by_cases qa : owns (b.Q a) <;>
        simp only [pa, qa, ite_true, ite_false, Nat.mul_zero] <;> omega
  · unfold mass Slots.selected
    change (((Slots.items d.cnf).map b.ordinary).map _).sum = _
    induction Slots.items d.cnf with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, h.wo, Nat.mul_add, decide_eq_true_eq] at ih ⊢
      by_cases oa : owns (b.ordinary a) <;>
        simp only [oa, ite_true, ite_false, Nat.mul_zero] <;> omega

theorem ofCeiling (h : b.Design) (g : b.G1) {s : b.Valid}
    (offset : mass b.fixed b.w (b.side s.val) = b.offset)
    (top : b.patch.load s = b.cap) : ∃ x, Reading b s x := by
  classical
  let owns := b.side s.val
  let p := fun l => owns (b.P l)
  let q := fun l => owns (b.Q l)
  have atCap : mass b.items b.w owns + mass b.lights b.w owns = b.scale * d.U := by
    change mass (b.fixed ++ b.items ++ b.lights) b.w (b.side s.val) =
      b.offset + b.scale * d.U at top
    rw [Inventory.append, Inventory.append, offset, Nat.add_assoc] at top
    exact Nat.add_left_cancel top
  have scaled : ∀ a ∈ b.items, b.scale ∣ b.w a :=
    Inventory.scaled d.hardware b.P b.Q b.ordinary b.w b.scale h.wp h.wq h.wo
  have unit : ∀ v ∈ b.lights, b.w v = 1 := by
    intro v mem
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
    exact h.wy l
  have extra : ∀ l, ¬owns (b.Y l) := fun l =>
    Extras.rightAtCap scaled unit h.large atCap (List.mem_map.mpr ⟨l,d.label_mem _,rfl⟩)
  have excluded : ∀ l, ¬(p l ∧ q l) := fun l =>
    Extras.rightPartner (extra l) (g.roots s _) (h.extra l) (h.neighbors s.val l)
  have lightZero : mass b.lights b.w owns = 0 := by
    have div : b.scale ∣ mass b.lights b.w owns :=
      (Nat.dvd_add_right (Extras.divisible scaled)).mp (atCap ▸ Nat.dvd_mul_right _ _)
    exact Nat.eq_zero_of_dvd_of_lt div (Nat.lt_of_le_of_lt (Extras.unitBound unit) h.large)
  obtain ⟨u,agree,eq⟩ := exactSplit h owns
  rw [lightZero,Nat.add_zero] at atCap
  have pos : 0 < b.scale := Nat.lt_of_le_of_lt (Nat.zero_le _) h.large
  have raw : SingleCut.Column.raw d.hardware p q + SingleCut.Column.extra d.hardware u = d.U :=
    Nat.eq_of_mul_eq_mul_left pos (eq.symm.trans atCap)
  obtain ⟨x,hx,c⟩ := d.read (j := u) excluded raw
  have full := d.budget.occupied (j := u) excluded raw
  have partners : ∀ l, q l ↔ ¬p l :=
    fun l => ⟨fun ql pl => excluded l ⟨pl,ql⟩, fun np => (full l).resolve_left np⟩
  refine ⟨x,hx,c,partners,extra,u,?_,agree⟩
  have canonical : SingleCut.Column.raw d.hardware p q =
      SingleCut.Column.base d.hardware (SingleCut.Column.choose x) := by
    unfold SingleCut.Column.raw SingleCut.Column.base
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨i,a⟩ _
    by_cases e : x i = a <;>
      simp [partners, c, SingleCut.Column.choose, SingleCut.Column.cost,e]
  rw [canonical] at raw
  exact Nat.add_left_cancel (raw.trans (d.paid hx).symm)

end Bridge.Metric
