import SingleCut.Transfer

namespace Bridge.Leaf
open SingleCut
variable {ι J α : Type}

def hamming (xs : List J) (u v : J → Bool) : Nat :=
  xs.countP fun i => u i != v i

def cost (d : Problem ι) (x y : ι → Bool) : Nat :=
  6 + hamming (Slots.items d.cnf) (d.switches x) (d.switches y)

inductive Walk (R : α → α → Prop) (w : α → α → Nat) : α → α → Nat → Prop where
  | refl (a : α) : Walk R w a a 0
  | step {a b c : α} {n : Nat} : R a b → Walk R w b c n → Walk R w a c (w a b + n)

def unitCost (_ _ : α) : Nat := 1

abbrev Path (R : α → α → Prop) := Walk R unitCost
abbrev Flips (d : Problem ι) := Walk (Flip (Marked.models d.cnf)) (cost d)

variable {R : α → α → Prop} {w : α → α → Nat} {a b c : α} {n m : Nat}

theorem Walk.trans (p : Walk R w a b n) (q : Walk R w b c m) : Walk R w a c (n+m) := by
  induction p with
  | refl => rwa [Nat.zero_add]
  | step e _ ih => rw [Nat.add_assoc]; exact .step e (ih q)

theorem Walk.single (h : R a b) : Walk R w a b (w a b) := .step h (.refl _)

theorem Walk.reverse (s : ∀ {x y}, R x y → R y x) (r : ∀ x y, w x y = w y x)
    (p : Walk R w a b n) : Walk R w b a n := by
  induction p with
  | refl => exact .refl _
  | @step a b c k h _ ih =>
    rw [Nat.add_comm, r a b]
    exact ih.trans (.single (s h))

theorem Walk.reach (p : Walk R w a b n) : Reach R a b := by
  induction p with
  | refl => exact .refl _
  | step e _ ih => exact .step e ih

theorem Reach_to_walk (h : Reach R a b) (w : α → α → Nat) : ∃ n, Walk R w a b n := by
  induction h with
  | refl => exact ⟨0,.refl _⟩
  | step e _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.step e p⟩

end Bridge.Leaf
