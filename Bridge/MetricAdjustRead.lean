import Bridge.MetricAdjustUp
import Bridge.Metric

namespace Bridge.Metric.Adjust
open SingleCut SingleCut.Marked SingleCut.Column SingleCut.Column.Seat
open SingleCut.Spokes Plan Padded Leaf
variable {n m k : Nat} {I : Instance n} {t : Labels I.problem m} {test : Masks.Mask m → Bool}
    {s : Bool} {u v : (body I.problem t test).Valid}

def retains (I : Instance n) (t : Labels I.problem m) (s : Bool) (a : Masks.Mask m) :=
  ∀ i : Var n, i ≠ .inr false →
    Reach (t.adj a) (.P (i,assignment I s i)) .left

theorem retains_mask : retains I t s (mask I t s) := by
  intro i hi
  apply Reach.single
  apply t.spoke _ _ true
  rw [mask,at_edge]
  rcases i with a|z
  · simp [bit,seats,assignment,pack,setting]
  · cases z
    · exact (hi rfl).elim
    · simp [bit,seats,assignment,pack,setting]

theorem loses : ¬ retains I t false (mask I t true) := by
  intro c
  have e := t.reached (seats I true) (I.problem.switches I.initial) (c (.inr true) (by simp))
  contradiction

theorem forced {x : Var n → Bool} (a : Reading (body I.problem t test) u x)
    (h : retains I t s u.val) : x = assignment I s := by
  have same (i : Var n) (hi : i ≠ .inr false) : x i = assignment I s i :=
    (a.code i _).mp (h i hi)
  have eq : x = pack I.start (x (.inr false)) s := by
    funext i
    rcases i with j|z
    · exact same (.inl j) (by simp)
    · cases z
      · rfl
      · exact same (.inr true) (by simp)
  have ok := a.legal
  rw [eq] at ok ⊢
  have no := (endpoints I.nodes I.marked I.start I.legal).2.2
  cases s <;> cases hx : x (.inr false)
  · rfl
  · rw [hx] at ok; exact (no.1 ok).elim
  · rw [hx] at ok; exact (no.2 ok).elim
  · rfl

theorem seek (g : (body I.problem t test).G1)
    (h : retains I t s u.val) (lost : ¬retains I t s v.val)
    (offset : mass (fixed I.problem) (w I.problem)
      ((body I.problem t test).side u.val) = first I.problem)
    (p : Path (body I.problem t test).move u v k) :
    ∃ z i j, Path (body I.problem t test).move u z i ∧
      Path (body I.problem t test).move z v j ∧ i + j = k ∧
      Reading (body I.problem t test) z (assignment I s) := by
  have des := design I.problem t test
  induction p with
  | refl => exact (lost h).elim
  | @step a b c l e path ih =>
    by_cases top : (body I.problem t test).patch.load a = (body I.problem t test).cap
    · obtain ⟨x,r⟩ := ofCeiling des g offset top
      exact ⟨a,0,_,.refl _,.step e path,Nat.zero_add _,forced r h ▸ r⟩
    have keep : retains I t s b.val := by
      intro i ne
      apply Classical.byContradiction
      intro gone
      exact top ((Body.window des g).loss (s := a) (t := b) (i := i) (b := assignment I s i)
        e (h i ne) gone).1
    obtain ⟨z,i,j,pre,post,eq,r⟩ := ih keep lost
      ((Body.fixed_mass des g (s := a) (t := b) (.single e)).symm.trans offset)
    exact ⟨z,_,j,.step e pre,post,by unfold unitCost; omega,r⟩

theorem mask_offset (g : (body I.problem t test).G1) (f : (body I.problem t test).G2)
    (s : Bool) :
    mass (fixed I.problem) (w I.problem) ((body I.problem t test).side (mask I t s)) =
    first I.problem := by
  have r := Spokes.realizes I.problem.hardware t.layout test f
  have p := (forward I r s).2
  have q := validPath (b := body I.problem t test)
    (f.endpoint_valid (legal I s)) (f _ _ (fits I s)) p
  exact (Body.fixed_mass (design I.problem t test) g q.reach).symm.trans
    (baseline I.problem t test (assignment I s))

end Bridge.Metric.Adjust
