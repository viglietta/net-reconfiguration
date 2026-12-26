import Bridge.LeafSite

namespace Bridge.Leaf
open SingleCut SingleCut.Column SingleCut.Spokes Plan
variable {ι J : Type} {s m : Nat}

def free (a : Seats ι) : Site ι J → Prop
  | .pair l .P => setting (a l) .Y = false
  | .pair l .Q => setting (a l) .Y = true
  | _ => True

private theorem changed {u v : Seat} (turn : Turn u v) {p : Part}
    (diff : setting u p ≠ setting v p) :
    match p with
    | .P => setting u .Y = false ∧ setting v .Y = false
    | .Q => setting u .Y = true ∧ setting v .Y = true
    | .Y => True := by
  induction turn with
  | back _ ih =>
    specialize ih diff.symm
    cases p <;> simp only at * <;> grind
  | _ => cases p <;> simp [setting] <;> exact diff rfl

private theorem clear {a b : Seats ι} {l : ι × Bool} (turn : Turn (a l) (b l))
    {p : Part} (diff : setting (a l) p ≠ setting (b l) p) :
    free a (.pair l p : Site ι J) ∧ free b (.pair l p : Site ι J) := by
  have h := changed turn diff
  cases p
  · exact h
  · exact h
  · exact ⟨trivial,trivial⟩

private theorem head (z : Site ι J) (b : Bool) :
    (Row.pick z b : Row ι J s).ends.1 = point z := by
  cases z with
  | ordinary => rfl
  | pair l p => cases p <;> rfl

private theorem injective {z w : Site ι J} (e : point (s := s) z = point w) : z = w := by
  cases z with
  | ordinary => cases w with
    | ordinary => simpa [point] using e
    | pair l p => cases p <;> simp [point] at e
  | pair l p => cases w with
    | ordinary => cases p <;> simp [point] at e
    | pair k q => cases p <;> cases q <;> simp [point] at e ⊢ <;> exact e

private theorem not_tail (a : Seats ι) (j : Switches J) (z w : Site ι J)
    (hz : free a z) :
    (Row.pick w (bit a j w) : Row ι J s).ends.2 ≠ point z := by
  cases w with
  | ordinary i =>
    cases z with
    | ordinary => cases h : j i <;> simp [Row.ends,point,root,bit,h]
    | pair l p => cases p <;> cases h : j i <;> simp [Row.ends,point,root,bit,h]
  | pair k q =>
    cases z with
    | ordinary => cases q <;> cases h : a k <;> simp [Row.ends,point,root,bit,h,setting]
    | pair l p =>
      cases q <;> cases p <;> cases h : a k <;>
        simp [Row.ends,point,root,bit,h,setting]
      all_goals intro eq; subst l; simp [free,h,setting] at hz

private theorem unique (a : Seats ι) (j : Switches J) (z : Site ι J) (hz : free a z)
    (r : Row ι J s) (cut : Row.selected a j r = true)
    (ends : r.ends.1 = point z ∨ r.ends.2 = point z) :
    r = Row.pick z (bit a j z) := by
  cases r with
  | pick w b =>
    have eq : bit a j w = b := eq_of_beq cut
    subst b
    rcases ends with first|last
    · rw [head] at first
      rw [injective first]
    · exact (not_tail a j z w hz last).elim
  | link | brace => contradiction
  | _ =>
    cases z with
    | ordinary => simp [Row.ends,point] at ends
    | pair l p => cases p <;> simp [Row.ends,point] at ends

variable {t : Table ι J s m} {num : Vertex ι J s → Nat} {inc : Nat → Fin m → Prop}
    {valid : Masks.Mask m → Bool}

theorem Numbered.sole (numbering : Numbered t num inc)
    {a : Seats ι} {j : Switches J} {z : Site ι J} (hz : free a z) :
    Sole inc (num (point z)) (place t.layout a j) (t.edge z (bit a j z)) := by
  intro e
  rw [numbering, eq_comm (a := e), ← t.spec]
  change ((_ ∨ _) ∧ Row.selected a j (t.row e) = true) ↔ _
  constructor
  · exact fun ⟨ends,cut⟩ => unique a j z hz _ cut ends
  · intro eq
    rw [eq]
    exact ⟨.inl (head _ _),by simp [Row.selected,Row.index]⟩

theorem Numbered.exchange (numbering : Numbered t num inc)
    {a b : Seats ι} {i j : Switches J} (va : valid (place t.layout a i) = true)
    (vb : valid (place t.layout b j) = true) {z : Site ι J} (fa : free a z) (fb : free b z)
    (diff : bit a i z ≠ bit b j z) (same : ∀ w, w ≠ z → bit a i w = bit b j w) :
    Step valid inc (place t.layout a i) (place t.layout b j) := by
  refine ⟨Spokes.exchange t.layout valid va vb z diff same, num (point z), _, _, ?_,
    numbering.sole fa, numbering.sole fb⟩
  exact fun eq => diff (t.layout.distinct (s := z) (t := z) eq).2

theorem Numbered.realizes (numbering : Numbered t num inc) (h : Hardware ι J)
    (g2 : ∀ a j, Fits h a j → valid (place t.layout a j) = true) :
    Realizes h (Step valid inc) (place t.layout) where
  turn := by
    intro a b j l fa fb move rest
    obtain ⟨p,change,same⟩ := turn_changes_one move
    obtain ⟨ha,hb⟩ := clear (J := J) move change
    refine numbering.exchange (g2 _ _ fa) (g2 _ _ fb) ha hb change ?_
    intro u hn
    cases u with
    | ordinary => rfl
    | pair k q =>
      by_cases eq : k = l
      · subst k
        exact same q (by intro e; subst q; exact hn rfl)
      · simp [bit,rest k eq]
  toggle := by
    intro a i j l fi fj change rest
    refine numbering.exchange (g2 _ _ fi) (g2 _ _ fj) (z := .ordinary l)
      trivial trivial change ?_
    intro u hn
    cases u with
    | pair => rfl
    | ordinary k => exact rest k (by intro e; subst k; exact hn rfl)

end Bridge.Leaf
