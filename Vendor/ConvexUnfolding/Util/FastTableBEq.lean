module

public import ConvexUnfolding.Util.FastTable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Boolean equality of indexed tables

`FastTable.beqT eq` compares two `FastTable.Tree`s node by node with the recursor of `Tree`,
using `eq` at the leaves. `beqT_sound` turns a `true` result into an equation, so a table
equality `T = FastTable.ofChunks t` can be checked by evaluating `beqT` instead of the derived
`DecidableEq` instance, which is about twice as expensive in the kernel.
-/

@[expose] public section

namespace FastTable

/-- Node-by-node comparison of two trees, with `eq` at the leaves. -/
noncomputable def beqT {α : Type} (eq : α → α → Bool) : Tree α → Tree α → Bool :=
  Tree.rec (motive := fun _ => Tree α → Bool)
    (fun s => Tree.casesOn (motive := fun _ => Bool) s true (fun _ _ => false) (fun _ _ _ => false))
    (fun k a s => Tree.casesOn (motive := fun _ => Bool) s false
      (fun k' a' => Nat.beq k k' && eq a a') (fun _ _ _ => false))
    (fun m _ _ hx hy s => Tree.casesOn (motive := fun _ => Bool) s false (fun _ _ => false)
      (fun m' x' y' => Nat.beq m m' && hx x' && hy y'))

theorem beqT_sound {α : Type} (eq : α → α → Bool) (heq : ∀ a b, eq a b = true → a = b) :
    ∀ t s : Tree α, beqT eq t s = true → t = s := by
  intro t
  induction t with
  | e =>
    intro s h
    cases s with
    | e => rfl
    | l k a => exact absurd h Bool.false_ne_true
    | n m x y => exact absurd h Bool.false_ne_true
  | l k a =>
    intro s h
    cases s with
    | e => exact absurd h Bool.false_ne_true
    | l k' a' =>
      have h' : (Nat.beq k k' && eq a a') = true := h
      rw [Bool.and_eq_true] at h'
      rw [Nat.eq_of_beq_eq_true h'.1, heq _ _ h'.2]
    | n m x y => exact absurd h Bool.false_ne_true
  | n m x y ihx ihy =>
    intro s h
    cases s with
    | e => exact absurd h Bool.false_ne_true
    | l k a => exact absurd h Bool.false_ne_true
    | n m' x' y' =>
      have h' : (Nat.beq m m' && beqT eq x x' && beqT eq y y') = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h'
      rw [Nat.eq_of_beq_eq_true h'.1.1, ihx x' h'.1.2, ihy y' h'.2]

/-- Equality of natural numbers for `beqT`. -/
def eqNat (a b : Nat) : Bool := Nat.beq a b

theorem eqNat_sound (a b : Nat) (h : eqNat a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- Equality of triples of natural numbers for `beqT`. -/
def eqNat3 (a b : Nat × Nat × Nat) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2

theorem eqNat3_sound (a b : Nat × Nat × Nat) (h : eqNat3 a b = true) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have h' : (Nat.beq a1 b1 && Nat.beq a2 b2 && Nat.beq a3 b3) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  rw [Nat.eq_of_beq_eq_true h'.1.1, Nat.eq_of_beq_eq_true h'.1.2, Nat.eq_of_beq_eq_true h'.2]

/-- Equality of pairs of triples of natural numbers for `beqT`. -/
def eqNat33 (a b : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool := eqNat3 a.1 b.1 && eqNat3 a.2 b.2

theorem eqNat33_sound (a b : (Nat × Nat × Nat) × (Nat × Nat × Nat)) (h : eqNat33 a b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have h' : (eqNat3 a1 b1 && eqNat3 a2 b2) = true := h
  rw [Bool.and_eq_true] at h'
  rw [eqNat3_sound _ _ h'.1, eqNat3_sound _ _ h'.2]

/-- A table of chunks equals another when `beqT` accepts them. -/
theorem eq_of_beqT2 {α : Type} (eq : α → α → Bool) (heq : ∀ a b, eq a b = true → a = b)
    (T S : Tree (Tree α)) (h : beqT (beqT eq) T S = true) : T = S :=
  beqT_sound (beqT eq) (beqT_sound eq heq) T S h

/-! ## One-pass construction

`buildN f n k l` builds the same tree as `build f k (l.take n)` and also returns `l.drop n`, in
one pass over the list (no `length`, `take` or `drop` at each level). -/

/-- The tree of the first `n` entries of `l` at positions `k, k+1, …`, and the remaining list. -/
def buildN {α : Type} : Nat → Nat → Nat → List α → Tree α × List α
  | _, 0, _, l => (.e, l)
  | _, 1, k, a :: r => (.l k a, r)
  | _, 1, _, [] => (.e, [])
  | 0, n + 2, _, l => (.e, l.drop (n + 2))
  | f + 1, n + 2, k, l =>
    let h := (n + 2) / 2
    let p := buildN f h k l
    let q := buildN f (n + 2 - h) (k + h) p.2
    (.n (k + h) p.1 q.1, q.2)

theorem buildN_eq {α : Type} : ∀ (f n k : Nat) (l : List α), n ≤ l.length →
    buildN f n k l = (build f k (l.take n), l.drop n) := by
  intro f
  induction f with
  | zero =>
    intro n k l hn
    match n, l with
    | 0, l => simp [buildN, build]
    | 1, a :: r => simp [buildN, build]
    | 1, [] => simp at hn
    | n + 2, l =>
      obtain ⟨a, b, r, rfl⟩ : ∃ a b r, l = a :: b :: r := by
        match l with
        | a :: b :: r => exact ⟨a, b, r, rfl⟩
        | [] => simp at hn
        | [_] => simp at hn
      simp [buildN, build]
  | succ f ih =>
    intro n k l hn
    match n, l with
    | 0, l => simp [buildN, build]
    | 1, a :: r => simp [buildN, build]
    | 1, [] => simp at hn
    | n + 2, l =>
      obtain ⟨a, b, r, rfl⟩ : ∃ a b r, l = a :: b :: r := by
        match l with
        | a :: b :: r => exact ⟨a, b, r, rfl⟩
        | [] => simp at hn
        | [_] => simp at hn
      have hl : n ≤ r.length := by simp at hn; omega
      have hh : (n + 2) / 2 ≤ (a :: b :: r).length := by simp; omega
      have h1 := ih ((n + 2) / 2) k (a :: b :: r) hh
      have hh2 : n + 2 - (n + 2) / 2 ≤ ((a :: b :: r).drop ((n + 2) / 2)).length := by simp; omega
      have h2 := ih (n + 2 - (n + 2) / 2) (k + (n + 2) / 2) ((a :: b :: r).drop ((n + 2) / 2)) hh2
      have hlen : (a :: b :: List.take n r).length / 2 = (n + 2) / 2 := by
        simp [List.length_take, Nat.min_eq_left hl]; omega
      simp only [buildN, h1, h2]
      show (Tree.n (k + (n + 2) / 2) _ _, _) = (build (f + 1) k (a :: b :: List.take n r), _)
      rw [show build (f + 1) k (a :: b :: List.take n r) =
          Tree.n (k + (a :: b :: List.take n r).length / 2)
            (build f k ((a :: b :: List.take n r).take ((a :: b :: List.take n r).length / 2)))
            (build f (k + (a :: b :: List.take n r).length / 2)
              ((a :: b :: List.take n r).drop ((a :: b :: List.take n r).length / 2))) from rfl, hlen]
      have e1 : (a :: b :: List.take n r).take ((n + 2) / 2) = (a :: b :: r).take ((n + 2) / 2) := by
        rw [show a :: b :: List.take n r = (a :: b :: r).take (n + 2) from rfl, List.take_take]
        congr 1; omega
      have e2 : (a :: b :: List.take n r).drop ((n + 2) / 2) =
          ((a :: b :: r).drop ((n + 2) / 2)).take (n + 2 - (n + 2) / 2) := by
        rw [show a :: b :: List.take n r = (a :: b :: r).take (n + 2) from rfl, List.drop_take]
      have e3 : ((a :: b :: r).drop ((n + 2) / 2)).drop (n + 2 - (n + 2) / 2) = (a :: b :: r).drop (n + 2) := by
        rw [List.drop_drop]; congr 1; omega
      rw [e1, e2, e3]

/-- The tree of a list, built in one pass. -/
def ofListN {α : Type} (l : List α) : Tree α := (buildN l.length l.length 0 l).1

theorem ofListN_eq {α : Type} (l : List α) : ofListN l = ofList l := by
  unfold ofListN ofList
  rw [buildN_eq _ _ _ _ (Nat.le_refl _), List.take_length]

/-- The tree of a table of chunks, built in one pass per level. -/
def ofChunksN {α : Type} (t : List (List α)) : Tree (Tree α) := ofListN (t.map ofListN)

theorem ofChunksN_eq {α : Type} (t : List (List α)) : ofChunksN t = ofChunks t := by
  unfold ofChunksN ofChunks
  rw [ofListN_eq]
  congr 1
  exact List.map_congr_left (fun l _ => ofListN_eq l)

/-- A literal table of chunks equals `ofChunks t` when `beqT` accepts it against `ofChunksN t`. -/
theorem eq_ofChunks_of_beqT {α : Type} (eq : α → α → Bool) (heq : ∀ a b, eq a b = true → a = b)
    (T : Tree (Tree α)) (t : List (List α)) (h : beqT (beqT eq) T (ofChunksN t) = true) :
    T = ofChunks t := by
  rw [← ofChunksN_eq]; exact eq_of_beqT2 eq heq T _ h

theorem lkc_ofChunks {α : Type} (c : Nat) (d : α) (t : List (List α)) (i : Nat) :
    lkc c d (ofChunks t) i = (t.getD (i / c) []).getD (i % c) d := by
  unfold lkc ofChunks
  rw [get_ofList]
  have : (t.map ofList).getD (i / c) Tree.e = ofList (t.getD (i / c) []) := by
    rw [getD_eq, getD_eq, List.getElem?_map]
    cases t[i / c]? <;> rfl
  rw [this, get_ofList]

end FastTable
