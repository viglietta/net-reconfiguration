import Bridge.MetricPorts

namespace Bridge.Metric.Adjust
open SingleCut SingleCut.Marked SingleCut.Column SingleCut.Column.Seat
open SingleCut.Spokes Plan Padded Leaf
variable {n m : Nat} (I : Instance n)

open scoped Classical in
private theorem digit (F : CNF (Var n)) (C : Clause (Var n)) (l : Lit (Var n)) :
    Weights.rowWeight (C::F) l = Digits.count (fun k => k = l) C + 16 * Weights.rowWeight F l := by
  unfold Weights.rowWeight
  simp only [List.map_cons,Digits.number]
  congr 1
  exact congrArg List.length (List.filter_congr (fun x _ => by
    by_cases h : x = l <;> simp [h]))

private theorem upper (F : CNF (Var n)) (l j : Lit (Var n))
    (width : ∀ C ∈ F, C.length ≤ 5) (rest : CNF (Var n))
    (less : Weights.rowWeight rest l < Weights.rowWeight rest j) :
    Weights.rowWeight (F ++ rest) l < Weights.rowWeight (F ++ rest) j := by
  induction F with
  | nil => exact less
  | cons C F ih =>
    specialize ih (fun D h => width D (by simp [h]))
    rw [List.cons_append,digit,digit]
    have a := Digits.count_le (fun x => x = l) C
    have b := width C (by simp)
    omega

theorem weight (s : Bool) : I.problem.weight (.inr false,s) <
    I.problem.weight (.inr true,!s) := by
  have quiet (xs : List (Fin n)) :
      Weights.rowWeight ((xs.map Sum.inl).map Digits.labels) (.inr false,s) =
      Weights.rowWeight ((xs.map Sum.inl).map Digits.labels) (.inr true,!s) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.map_cons,digit,digit,ih]
      simp [Digits.labels,Digits.count]
  apply upper _ _ _ I.problem.width
  change Weights.rowWeight ((Instance.vars n).map Digits.labels) _ <
    Weights.rowWeight ((Instance.vars n).map Digits.labels) _
  rw [Instance.vars,List.map_cons,List.map_cons,digit,digit,digit,digit,quiet]
  cases s <;> simp [Digits.labels,Digits.count] <;> omega

private theorem adjust {ι J S : Type} {h : Hardware ι J} {step : S → S → Prop}
    {put : Seats ι → Switches J → S} (r : Realizes h step put)
    {a : Seats ι} {j : Switches J} {l o : ι × Bool}
    (top : base h a + extra h j = h.U) (old : a l = p) (other : a o = q)
    (less : h.discount l < h.discount o) :
    let dest := Alter (Alter a l q) o vacantQ
    Fits h dest j ∧ Path step (put a j) (put dest j) 5 := by
  dsimp only
  obtain ⟨path,ok⟩ := unset r top old
  let b := Alter a l q
  have aq : b o = q := (alter_other a q (by intro e; subst o; omega : o ≠ l)).trans other
  have lim := h.small o
  have e1 := base_alter h a l q
  rw [old] at e1
  have safe (w : Seat) (zero : SingleCut.Column.cost h.B (h.discount o) w = 0) :
      Fits h (Alter b o w) j := by
    have e := base_alter h b o w
    rw [aq,zero] at e
    unfold b at *
    simp only [SingleCut.Column.cost] at e e1
    unfold Fits
    omega
  have hp := safe vacantP rfl
  have hq := safe vacantQ rfl
  have e := r.turn (l := o) (ok j) hp (by change Turn (b o) _; rw [aq,alter_at]; exact .back .insert)
    (fun k hk => (alter_other b _ hk).symm)
  have f := r.turn (l := o) hp hq (by rw [alter_at,alter_at]; exact .back .transfer)
    (by intro k hk; rw [alter_other _ _ hk, alter_other _ _ hk])
  exact ⟨hq,path.trans (.step e (.single f))⟩

theorem forward {S : Type} {step : S → S → Prop}
    {put : Seats (Var n) → Switches (Slots.Item I.problem.cnf) → S}
    (r : Realizes I.problem.hardware step put) (s : Bool) :
    Fits I.problem.hardware (seats I s) (I.problem.switches I.initial) ∧
    Path step (put (choose (assignment I s)) (I.problem.switches (assignment I s)))
      (put (seats I s) (I.problem.switches I.initial)) 5 := by
  have a : choose (assignment I s) (.inr false,s) = p := by simp [choose,assignment,pack]
  have b : choose (assignment I s) (.inr true,!s) = q := by cases s <;> simp [choose,assignment,pack]
  have eq : Alter (Alter (choose (assignment I s)) (.inr false,s) q) (.inr true,!s) vacantQ =
      seats I s := by
    funext ⟨u,z⟩
    rcases u with i|k
    · by_cases e : I.start i = z <;> simp [Alter,seats,choose,assignment,pack,e]
    · cases k <;> cases z <;> cases s <;> simp [Alter,seats,choose,assignment,pack]
  have h := adjust r (I.problem.paid (legal I s)) a b (weight I s)
  dsimp only at h
  rw [eq,same_slots] at h
  rw [same_slots]
  exact h

theorem fits (s : Bool) : Fits I.problem.hardware (seats I s) (I.problem.switches I.initial) := by
  have r : Realizes I.problem.hardware (fun _ _ : Unit => True) (fun _ _ => ()) :=
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  exact (forward I r s).1

variable {t : Labels I.problem m} {test : Masks.Mask m → Bool} {inc : Nat → Fin m → Prop}
    {num : Point I.problem → Nat}

theorem up (numbering : Numbered t num inc) (f : (body I.problem t test).G2)
    {k : Nat} (p : Flips I.problem I.initial I.final k) :
    Path (Leaf.Step test inc) (mask I t false) (mask I t true) (k + 10) := by
  have r := numbering.realizes I.problem.hardware (valid := test) f
  have a := (forward I r false).2
  have b := (forward I r true).2
  rw [show k+10 = 5 + k + 5 by omega]
  exact ((a.reverse (fun e => e.symmetric) (fun _ _ => rfl)).trans
    (Leaf.lift _ numbering f p)).trans b

end Bridge.Metric.Adjust
