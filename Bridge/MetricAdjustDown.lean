import Bridge.MetricAdjustRead

namespace Bridge.Metric.Adjust
open SingleCut SingleCut.Marked SingleCut.Column SingleCut.Column.Seat
open SingleCut.Spokes Plan Padded Leaf
variable {n m k : Nat} {I : Instance n} {t : Labels I.problem m} {test : Masks.Mask m → Bool}
    {s : Bool} {u v : (body I.problem t test).Valid}

private theorem active (l : Lit (Var n)) (part : Part) (z : Bool)
    (setting : bit (seats I s) (I.problem.switches I.initial) (.pair l part) = z) :
    let r : RowSchedule.Entry I.problem := .pick (.pair l part) z
    t.adj (mask I t s) r.ends.1 r.ends.2 := by
  let e := t.edge (.pair l part) z
  have eq := (t.spec e (.pair l part) z).mpr rfl
  refine ⟨e,?_,?_,Or.inl ?_⟩
  · simp [eq,Row.inside]
  · change mask I t s e = true
    rw [mask]
    rw [show e = t.layout.edge (.pair l part) z from rfl,at_edge,setting]
    simp
  · simp [eq]

theorem five (g : (body I.problem t test).G1)
    (path : Path (body I.problem t test).move u v k) (start : u.val = mask I t s)
    (r : Reading (body I.problem t test) v (assignment I s)) : 5 ≤ k := by
  let a : Lit (Var n) := (.inr false,s)
  let b : Lit (Var n) := (.inr true,!s)
  obtain ⟨L,len,pay⟩ := charges path
  rw [start] at pay
  let owns := (body I.problem t test).side v.val
  have p : owns (.P a) := (r.code (.inr false) s).mpr rfl
  have q : ¬owns (.Q a) := fun h => (r.partner a).mp h p
  have z : owns (.Q b) := (r.partner b).mpr (fun h => by
    have h' := (r.code (.inr true) (!s)).mp h
    cases s <;> contradiction)
  have none {x : Point I.problem} (hx : owns x) : ¬ t.adj v.val x .right :=
    fun e => g.sep v ((hx.reverse Forest.cutAdj_symm).trans (.single e))
  have sb : seats I s b = .vacantQ := by cases s <;> rfl
  have pa : Vertex.P a ∈ L :=
    pay _ .right (active a .P false (I := I) (s := s) rfl) (none p) rfl rfl
  have qa : Vertex.Q a ∈ L :=
    pay _ .left (active a .Q true (I := I) (s := s) rfl) (fun e => q (.single e)) rfl rfl
  have ya : Vertex.Y a ∈ L :=
    pay _ (.P a) (active a .Y true (I := I) (s := s) rfl)
      (fun e => r.extra a (.step e p)) rfl rfl
  have qb : Vertex.Q b ∈ L :=
    pay _ .right (active b .Q false (I := I) (s := s) (by rw [bit,sb]; rfl)) (none z) rfl rfl
  have yb : Vertex.Y b ∈ L :=
    pay _ (.Q b) (active b .Y false (I := I) (s := s) (by rw [bit,sb]; rfl))
      (fun e => r.extra b (.step e z)) rfl rfl
  let old : List (Point I.problem) := [.P a,.Q a,.Y a,.Q b,.Y b]
  have nd : old.Nodup := by simp [old,a,b]
  have sub : old ⊆ L := by
    intro i hi
    simp only [old,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact Nat.le_trans (nd.length_le_of_subset sub) len

private theorem sum {k i r l j s : Nat} (h : i + r = k) (q : l + j = r)
    (hi : 5 ≤ i) (hl : 5 ≤ l) (lim : s ≤ 0+j) : s + 10 ≤ k := by omega

private theorem trim (g : (body I.problem t test).G1) (f : (body I.problem t test).G2)
    (start : u.val = mask I t s)
    (miss : ¬retains I t s v.val) (a : Path (body I.problem t test).move u v k) :
    ∃ z i r, Path (body I.problem t test).move z v r ∧ i + r = k ∧
      Reading (body I.problem t test) z (assignment I s) ∧ 5 ≤ i ∧
      mass (fixed I.problem) (w I.problem) ((body I.problem t test).side z.val) =
        first I.problem := by
  have off : mass (fixed I.problem) (w I.problem) ((body I.problem t test).side u.val) =
        first I.problem := by rw [start]; exact mask_offset g f s
  have keep : retains I t s u.val := by rw [start]; exact retains_mask
  obtain ⟨z,i,r,pre,post,eq,ru⟩ := seek (s := s) g keep miss off a
  exact ⟨z,i,r,post,eq,ru,five g pre start ru,
    (Body.fixed_mass (design I.problem t test) g pre.reach).symm.trans off⟩

theorem down (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows I.problem)
    (g : (body I.problem t test).G1) (f : (body I.problem t test).G2)
    (p : Path (Masks.Step test) (mask I t false) (mask I t true) k) :
    ∃ j, Flips I.problem I.initial I.final j ∧ j + 10 ≤ k := by
  have a := validPath (b := body I.problem t test) (f _ _ (fits I false))
    (f _ _ (fits I true)) p
  obtain ⟨u,i,r,post,eq,ru,h₁,off⟩ := trim (s := false) g f rfl loses a
  have miss : ¬retains I t true u.val := by
    intro h
    have neq := (ru.code (.inr true) true).mp (h (.inr true) (by simp))
    exact Bool.noConfusion neq
  have sym : ∀ {x y}, (body I.problem t test).move x y → (body I.problem t test).move y x :=
    fun e => Masks.Step.symmetric e
  obtain ⟨v,l,m',mid,eq',rv,h₂,_⟩ := trim (s := true) g f rfl miss
    (post.reverse sym (fun _ _ => rfl))
  obtain ⟨j,q,bound⟩ := Metric.project (t := t) (test := test) (d := I.problem)
    rows g ru (.refl _) ru.code.retains off rv
    (mid.reverse sym (fun _ _ => rfl))
  exact ⟨j,q,sum eq eq' h₁ h₂ bound⟩

end Bridge.Metric.Adjust
