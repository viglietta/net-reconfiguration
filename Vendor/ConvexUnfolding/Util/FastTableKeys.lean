module

public import ConvexUnfolding.Util.FastTable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sparse tables

A `FastTable.Tree` may hold entries at arbitrary positions. `keys T` lists the positions that
hold an entry; a lookup at any other position returns the default (`get_of_not_mem`). If one
kernel evaluation confirms the entry at every key, every lookup that does not return the default
returns the confirmed value (`get_sparse`).
-/

@[expose] public section

namespace FastTable

/-- The positions that hold an entry, from left to right. -/
def keys {α : Type} : Tree α → List Nat
  | .e => []
  | .l k _ => [k]
  | .n _ x y => keys x ++ keys y

theorem get_of_not_mem {α : Type} (d : α) : ∀ (T : Tree α) (i : Nat), i ∉ keys T → get d T i = d
  | .e, _, _ => rfl
  | .l k a, i, h => by
    rw [get_l]
    have hk : i ≠ k := fun he => h (by simp [keys, he])
    simp [hk]
  | .n m x y, i, h => by
    rw [get_n]
    simp only [keys, List.mem_append, not_or] at h
    split
    · exact get_of_not_mem d x i h.1
    · exact get_of_not_mem d y i h.2

/-- A lookup that does not return the default returns the confirmed value. -/
theorem get_sparse {α : Type} [DecidableEq α] (d : α) (T : Tree α) (f : Nat → α) (ks : List Nat)
    (hk : keys T = ks) (h : ks.all (fun i => decide (get d T i = f i)) = true) (i : Nat)
    (hi : get d T i ≠ d) : get d T i = f i := by
  have hm : i ∈ ks := by
    rw [← hk]
    exact Classical.byContradiction (fun hn => hi (get_of_not_mem d T i hn))
  exact of_decide_eq_true (List.all_eq_true.mp h i hm)

end FastTable
