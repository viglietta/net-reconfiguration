import Bridge.Crossings

namespace Bridge.Crossings
variable {ab : Nat → Nat × Nat} {vs es : List Nat} {c : Nat}

def add (a b : Color) : Color := fun v => xor (a v) (b v)

theorem Supported.add {B D : Color} (h : Supported vs B) (k : Supported vs D) :
    Supported vs (Crossings.add B D) := by
  intro v hv
  simp [Crossings.add,h v hv,k v hv]

theorem entry_add (ab : Nat → Nat × Nat) (a b : Color) (i : Nat) :
    entry ab (add a b) i = xor (entry ab a i) (entry ab b i) := by
  unfold entry add
  cases a (ab i).1 <;> cases a (ab i).2 <;> cases b (ab i).1 <;> cases b (ab i).2 <;> rfl

theorem entry_zero (ab : Nat → Nat × Nat) (B : Color) (i : Nat) :
    entry ab B i = false ↔ B (ab i).1 = B (ab i).2 := by
  unfold entry
  cases B (ab i).1 <;> cases B (ab i).2 <;> decide

theorem pivot (nd : vs.Nodup) (size : vs.length = es.length)
    (ker : Trivial ab vs es) (c : Nat) (B : Color) (hB : Supported vs B) (on : B c = true) :
    ∃ i ∈ es, entry ab B i = true ∧
      ∃ D, Supported vs D ∧ D c = true ∧ ∀ j ∈ es, entry ab D j = decide (j = i) := by
  suffices reduce : ∀ S : List Nat, ∀ X, Supported vs X → X c = true →
      (∀ j ∈ es, entry ab X j = true → j ∈ S) →
      ∃ i ∈ es, entry ab X i = true ∧
        ∃ D, Supported vs D ∧ D c = true ∧ ∀ j ∈ es, entry ab D j = decide (j = i) from
    reduce es B hB on (fun _ h _ => h)
  intro S
  induction S with
  | nil =>
    intro X hx xc sub
    have zero := ker X hx (fun i hi => (entry_zero _ _ _).mp
      (Bool.eq_false_iff.mpr (fun e => List.not_mem_nil (sub _ hi e)))) c
    simp [xc] at zero
  | cons a S ih =>
    intro X hx xc sub
    by_cases act : a ∈ es ∧ entry ab X a = true
    · obtain ⟨Y,hy,ey⟩ := solve nd size ker (fun i => decide (i=a))
      cases yc : Y c with
      | true => exact ⟨a,act.1,act.2,Y,hy,yc,ey⟩
      | false =>
        have eq (j : Nat) (hj : j ∈ es) (live : entry ab (add X Y) j = true) :
            entry ab X j = true ∧ j ≠ a := by
          rw [entry_add,ey j hj] at live
          by_cases e : j = a
          · subst j
            simp [act.2] at live
          · exact ⟨by simpa [e] using live,e⟩
        have less (j : Nat) (hj : j ∈ es) (live : entry ab (add X Y) j = true) : j ∈ S := by
          have t := eq j hj live
          exact (List.mem_cons.mp (sub j hj t.1)).resolve_left t.2
        obtain ⟨i,hi,live,w⟩ := ih _ (hx.add hy) (by simp [add,xc,yc]) less
        exact ⟨i,hi,(eq i hi live).1,w⟩
    · apply ih X hx xc
      intro j hj h
      apply (List.mem_cons.mp (sub j hj h)).resolve_left
      rintro rfl
      exact act ⟨hj,h⟩

end Bridge.Crossings
