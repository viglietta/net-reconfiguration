import Bridge.MetricRows
import Bridge.MetricRead

namespace Bridge.Metric
open SingleCut Plan Padded

variable {ι : Type} {d : Problem ι} {m : Nat}
    {t : Labels d m} {test : Masks.Mask m → Bool}
    {s c : (body d t test).Valid} {x y : ι → Bool}

private theorem congrOwner {u v : Point d} (e : t.adj s.val u v) :
    (body d t test).side s.val u ↔ (body d t test).side s.val v :=
  ⟨fun p => .step (Forest.cutAdj_symm e) p,fun p => .step e p⟩

private theorem leave (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows d)
    {mask : Masks.Mask m} {u w : Point d}
    (path : Reach (t.adj mask) u w) (start : group u ≠ none) (endpt : group w = none) :
    ∃ a b, group a = group u ∧ group b = none ∧
      Reach (t.adj mask) u a ∧ t.adj mask a b := by
  induction path with
  | refl => exact (start endpt).elim
  | @step u v w e _ ih =>
    by_cases h : group v = none
    · exact ⟨u,v,rfl,h,.refl _,e⟩
    have eq := ((edge_group rows e).resolve_left start).resolve_left h
    obtain ⟨a,b,ha,hb,p,q⟩ := ih h endpt
    exact ⟨a,b,ha.trans eq.symm,hb,.step e p,q⟩

theorem gate (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows d)
    (g : (body d t test).G1) (r : Reading (body d t test) s x)
    {u : Point d} (inside : group u ≠ none) (main : core u) :
    ∃ v, group v = none ∧ t.adj s.val u v := by
  have toRoot : ∃ w, Reach (t.adj s.val) u w ∧ group w = none := by
    rcases g.roots s u with p|p
    · exact ⟨.left,p,rfl⟩
    · exact ⟨.right,p,rfl⟩
  obtain ⟨w,p,hw⟩ := toRoot
  obtain ⟨a,b,ha,hb,q,e⟩ := leave rows p inside hw
  have ce : core a := by
    cases a with
    | Y l =>
      rcases (design d t test).neighbors s.val l b e with h|h|h
      · subst b
        exact (r.extra l (.single e)).elim
      · subst b
        contradiction
      · subst b
        contradiction
    | _ => trivial
  have same : (body d t test).side s.val u ↔ (body d t test).side s.val a :=
    ⟨fun h => (q.reverse Forest.cutAdj_symm).trans h, fun h => q.trans h⟩
  have opp (l : ι × Bool) : ¬((body d t test).side s.val (.P l) ↔
      (body d t test).side s.val (.Q l)) := by
    intro z
    have e' := z.trans (r.partner l)
    exact (e'.mp (e'.mpr (fun h => e'.mp h h))) (e'.mpr (fun h => e'.mp h h))
  have eq : u = a := by
    cases u <;> first | exact (inside rfl).elim | contradiction | skip
    all_goals cases a <;> first | contradiction | skip
    all_goals simp only [group,Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq] at ha
    all_goals subst_vars
    all_goals first | rfl | contradiction | exact (opp _ same).elim | exact (opp _ same.symm).elim
  exact ⟨b,hb,eq.symm ▸ e⟩

theorem freeze (g : (body d t test).G1)
    (path : Reach (body d t test).move s c) {v : Point d} (hv : group v = none) :
    (body d t test).side s.val v ↔ (body d t test).side c.val v := by
  have fixed (u : Point d) (hu : u ∈ Padded.fixed d) :
      (body d t test).side s.val u ↔ (body d t test).side c.val u := by
    have mem : u ∈ (body d t test).all := List.mem_append_left _ (List.mem_append_left _ hu)
    exact (Body.window (design d t test) g).freeze mem (pinned d _ hu) path
  cases v with
  | left => exact ⟨fun _ => .refl _,fun _ => .refl _⟩
  | right => exact ⟨fun p => (g.sep s (p.reverse Forest.cutAdj_symm)).elim,
      fun p => (g.sep c (p.reverse Forest.cutAdj_symm)).elim⟩
  | first | last | spacer => exact fixed _ (by simp [Padded.fixed,pads])
  | _ => contradiction

theorem gate_loss (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows d)
    (g : (body d t test).G1) (r : Reading (body d t test) s x)
    (path : Reach (body d t test).move s c)
    {u : Point d} (inside : group u ≠ none) (main : core u)
    (change : ¬((body d t test).side s.val u ↔ (body d t test).side c.val u)) :
    ∃ v, group v = none ∧ t.adj s.val u v ∧ ¬t.adj c.val u v := by
  obtain ⟨v,hv,e⟩ := gate rows g r inside main
  refine ⟨v,hv,e,fun f => change ?_⟩
  exact (congrOwner (s := s) e).trans ((freeze g path hv).trans (congrOwner (s := c) f).symm)

theorem extra_loss (g : (body d t test).G1) (r : Reading (body d t test) s x)
    (q : Reading (body d t test) c y) (l : ι × Bool)
    (change : ¬((body d t test).side s.val (.P l) ↔ (body d t test).side c.val (.P l))) :
    ∃ v, core v ∧ t.adj s.val (.Y l) v ∧ ¬t.adj c.val (.Y l) v := by
  have path : Reach (t.adj s.val) (.Y l) .right := (g.roots s _).resolve_left (r.extra l)
  cases path with
  | @step _ v _ e _ =>
    have ne (f : t.adj c.val (.Y l) v) :
        (body d t test).side s.val v ↔ (body d t test).side c.val v :=
      ⟨fun h => (r.extra l (.step e h)).elim,fun h => (q.extra l (.step f h)).elim⟩
    rcases (design d t test).neighbors s.val l v e with eq|eq|eq
    · subst v
      exact (r.extra l (.single e)).elim
    · subst v
      exact ⟨.P l,trivial,e,fun f => change (ne f)⟩
    · subst v
      refine ⟨.Q l,trivial,e,fun f => change ?_⟩
      have h := ((r.partner l).symm.trans (ne f)).trans (q.partner l)
      exact ⟨fun a => Classical.byContradiction fun z => h.mpr z a,
        fun a => Classical.byContradiction fun z => h.mp z a⟩

theorem endpoint (g : (body d t test).G1)
    (hx : Marked.models d.cnf x) (ok : test ((body d t test).endpoint x) = true) :
    Reading (body d t test) ⟨_,ok⟩ x := by
  let b := body d t test
  let mask := b.endpoint x
  have own (v : Point d) : b.side mask v ↔
      owner (SingleCut.Column.choose x) (d.switches x) v = true := by
    constructor
    · intro p
      exact t.reached _ _ (v := .left) p
    · intro h
      rcases g.roots ⟨_,ok⟩ v with p|p
      · exact p
      · have no : owner (SingleCut.Column.choose x) (d.switches x) v = false :=
          t.reached _ _ (v := .right) p
        exact Bool.noConfusion (h.symm.trans no)
  refine ⟨hx, Body.code (design d t test) g x ok, ?_, ?_, d.switches x, rfl, ?_⟩
  · intro l
    change b.side mask (.Q l) ↔ ¬b.side mask (.P l)
    rw [own,own]
    by_cases hl : x l.1 = l.2 <;> simp [owner,SingleCut.Column.choose,hl,Spokes.setting]
  · intro l
    exact fun h => Bool.noConfusion ((own (.Y l)).mp h)
  · exact fun i => own (.ordinary i)

end Bridge.Metric
