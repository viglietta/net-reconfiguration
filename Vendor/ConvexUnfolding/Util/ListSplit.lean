module

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Checking `List.all` in pieces

`all_split` lets a long `l.all f = true` certificate be checked as a check of the first `n`
entries followed by a check of the rest.
-/

@[expose] public section

namespace FastTable

theorem all_split {α : Type} (f : α → Bool) (l : List α) (n : Nat)
    (h₁ : (l.take n).all f = true) (h₂ : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h₁, h₂]
  rfl

end FastTable
