import Bridge.MetricGate
import Bridge.MetricSlack

namespace Bridge.Metric
open SingleCut Plan Padded Leaf
variable {ι : Type} {d : Problem ι} {m n : Nat}
    {t : Labels d m} {test : Masks.Mask m → Bool}
    {s c : (body d t test).Valid} {x y : ι → Bool}

def ticket {J : Type} {k : Nat} (u v : Vertex ι J k) : Vertex ι J k :=
  match u, v with
  | .Y l, _ | _, .Y l => .Y l
  | .P l, _ => .P l
  | .Q l, _ => .Q l
  | .ordinary j, _ => .ordinary j
  | _, _ => v

private theorem main_charge {u v : Point d} (hu : group u ≠ none) (hv : group v = none) :
    ticket u v = u ∧ ticket v u = u := by
  cases u <;> first | exact (hu rfl).elim | skip
  all_goals cases v <;> first | contradiction | exact ⟨rfl,rfl⟩

private theorem extra_charge {v : Point d} (l : ι × Bool) (hv : core v) :
    ticket (.Y l) v = .Y l ∧ ticket v (.Y l) = .Y l := by
  cases v <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem charges (p : Path (body d t test).move s c n) :
    ∃ L : List (Point d), L.length ≤ n ∧
      ∀ u v, t.adj s.val u v → ¬ t.adj c.val u v → ticket u v = u → ticket v u = u → u ∈ L := by
  induction p with
  | refl => exact ⟨[],Nat.le_refl _,fun _ _ h g => (g h).elim⟩
  | @step a b c k e _ ih =>
    obtain ⟨L,len,cover⟩ := ih
    have del : Forest.AtMostOneLoss (t.adj a.val) (t.adj b.val) := Masks.Step.deletion e
    by_cases rm : ∃ u v, t.adj a.val u v ∧ ¬ t.adj b.val u v
    · obtain ⟨u,v,h,k'⟩ := rm
      refine ⟨ticket u v :: L,by simp only [List.length_cons,unitCost]; omega,?_⟩
      intro i j hij gone t1 t2
      by_cases mem : t.adj b.val i j
      · exact List.mem_cons_of_mem _ (cover _ _ mem gone t1 t2)
      · apply List.mem_cons.mpr
        left
        rcases del h k' hij mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact t1.symm
        · exact t2.symm
    · refine ⟨L,by unfold unitCost; omega,?_⟩
      intro i j h
      exact cover i j (Classical.byContradiction fun z => rm ⟨i,j,h,z⟩)

private def demands (d : Problem ι) (i : ι) (u v : Slots.Item d.cnf → Bool) : List (Point d) :=
  [.P (i,false), .Q (i,false), .Y (i,false), .P (i,true), .Q (i,true), .Y (i,true)] ++
  ((Slots.items d.cnf).filter (fun j => u j != v j)).map Vertex.ordinary

private theorem distinct (i : ι) (u v : Slots.Item d.cnf → Bool) : (demands d i u v).Nodup := by
  rw [demands,List.nodup_append]
  refine ⟨by simp,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ ((Slots.nodup d.cnf).filter _)
    exact fun ne e => ne (Vertex.ordinary.inj e)
  · intro a ha b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem price (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows d)
    (g : (body d t test).G1)
    (a : Reading (body d t test) s x) (b : Reading (body d t test) c y)
    (p : Path (body d t test).move s c n) (i : ι) (hi : x i ≠ y i) :
    Leaf.cost d x y ≤ n := by
  obtain ⟨L,len,cover⟩ := charges p
  let changed := fun u => ¬((body d t test).side s.val u ↔ (body d t test).side c.val u)
  have charge (u : Point d) (hu : group u ≠ none) (main : core u) (move : changed u) : u ∈ L := by
    obtain ⟨v,hv,e,f⟩ := gate_loss rows g a p.reach hu main move
    exact cover u v e f (main_charge hu hv).1 (main_charge hu hv).2
  have cp (z : Bool) : changed (.P (i,z)) := by
    intro eq
    have same := ((a.code i z).symm.trans eq).trans (b.code i z)
    cases hx : x i <;> cases hy : y i <;> cases z <;> simp_all only [Bool.false_eq_true,
      Bool.true_eq_false, not_true_eq_false, ne_eq, false_iff]
  have cq (z : Bool) : changed (.Q (i,z)) := by
    intro eq
    have h := ((a.partner (i,z)).symm.trans eq).trans (b.partner (i,z))
    exact cp z ⟨fun u => Classical.byContradiction fun v => h.mpr v u,
      fun u => Classical.byContradiction fun v => h.mp v u⟩
  have cy (z : Bool) : Vertex.Y (i,z) ∈ L := by
    obtain ⟨v,hv,e,f⟩ := extra_loss g a b (i,z) (cp z)
    exact cover _ v e f (extra_charge _ hv).1 (extra_charge _ hv).2
  obtain ⟨u,cu,pu⟩ := a.slots
  obtain ⟨v,cv,pv⟩ := b.slots
  have subset : demands d i u v ⊆ L := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact cy _ | exact charge _ (by simp [group]) trivial (cp _)
                       | exact charge _ (by simp [group]) trivial (cq _)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      have diff := (List.mem_filter.mp hj).2
      apply charge (.ordinary j) (by simp [group]) trivial
      intro eq
      have same := ((pu j).symm.trans eq).trans (pv j)
      cases hu : u j <;> cases hv : v j <;> simp [hu,hv] at diff same
  have bound := Nat.le_trans ((distinct i u v).length_le_of_subset subset) len
  have raw : 6 + hamming (Slots.items d.cnf) u v ≤ n := by
    simp [demands] at bound
    rw [hamming,List.countP_eq_length_filter]
    omega
  exact Nat.le_trans (Nat.add_le_add_left (minHamming cu cv) 6) raw

end Bridge.Metric
