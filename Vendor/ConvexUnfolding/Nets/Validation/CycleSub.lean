module

public import ConvexUnfolding.Nets.Validation.CycleKeys

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (C) data: every required triangle is a retained reference face

Module `ConvexUnfolding.Nets.Validation.CycleSub`. One kernel check: `req_sub`, the sorted
subset test of the required keys against the base keys. Both sides are sorted by `msortF`,
which is a permutation for any fuel. The check runs through `subG`, `msortG`, `mergeG` and
`splitG`, the same functions written with the recursors and `Nat.ble`/`Nat.beq` tests
(`subG_eq`, `msortG_eq`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

/-- `splitAlt`, written with the list recursor. -/
noncomputable def splitG (l : List Nat) : List Nat × List Nat :=
  List.rec (motive := fun _ => List Nat × List Nat) ([],[]) (fun x _ ih => (x :: ih.2, ih.1)) l

theorem splitG_eq : ∀ l : List Nat, splitG l = splitAlt l
  | [] => rfl
  | [_] => rfl
  | x::y::r => by
    have h := splitG_eq r
    show (x :: (y :: (splitG r).2, (splitG r).1).2, (y :: (splitG r).2, (splitG r).1).1) = _
    rw [h, splitAlt]

/-- `mergeF`, written with the recursor and `Nat.ble`. -/
noncomputable def mergeG (f : Nat) : List Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat) (fun xs ys => xs ++ ys)
    (fun _ ih xs ys => match xs, ys with
      | [], ys => ys
      | x::xs', [] => x::xs'
      | x::xs', y::ys' => cond (Nat.ble x y) (x :: ih xs' (y::ys')) (y :: ih (x::xs') ys')) f

theorem mergeG_eq : ∀ (f : Nat) (xs ys : List Nat), mergeG f xs ys = mergeF f xs ys
  | 0, xs, ys => rfl
  | f+1, [], ys => by cases ys <;> rfl
  | f+1, x::xs, [] => rfl
  | f+1, x::xs, y::ys => by
    show cond (Nat.ble x y) (x :: mergeG f xs (y::ys)) (y :: mergeG f (x::xs) ys) = _
    rw [mergeG_eq f xs (y::ys), mergeG_eq f (x::xs) ys, mergeF]
    by_cases h : x ≤ y
    · simp [h, Nat.ble_eq_true_of_le h]
    · have : Nat.ble x y = false := by
        cases e : Nat.ble x y
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true e) h
      simp [h, this]

/-- `msortF`, written with the recursor. -/
noncomputable def msortG (d : Nat) : List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun l => l)
    (fun _ ih l => mergeG l.length (ih (splitG l).1) (ih (splitG l).2)) d

theorem msortG_eq : ∀ (d : Nat) (l : List Nat), msortG d l = msortF d l
  | 0, l => rfl
  | d+1, l => by
    show mergeG l.length (msortG d (splitG l).1) (msortG d (splitG l).2) = _
    rw [msortG_eq d, msortG_eq d, mergeG_eq, splitG_eq, msortF]

/-- `subS`, written with the recursor and `Nat.beq`/`Nat.blt`. -/
noncomputable def subG (f : Nat) : List Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → List Nat → Bool) (fun _ _ => false)
    (fun _ ih xs ys => match xs, ys with
      | [], _ => true
      | _::_, [] => false
      | x::xs', y::ys' => cond (Nat.beq x y) (ih xs' (y::ys')) (cond (Nat.blt y x) (ih (x::xs') ys') false)) f

theorem subG_eq : ∀ (f : Nat) (xs ys : List Nat), subG f xs ys = subS f xs ys
  | 0, xs, ys => rfl
  | f+1, [], ys => rfl
  | f+1, x::xs, [] => rfl
  | f+1, x::xs, y::ys => by
    show cond (Nat.beq x y) (subG f xs (y::ys)) (cond (Nat.blt y x) (subG f (x::xs) ys) false) = _
    rw [subG_eq f xs (y::ys), subG_eq f (x::xs) ys, subS]
    by_cases h : x = y
    · subst h; simp [Nat.beq_refl]
    · have hb : Nat.beq x y = false := by
        cases e : Nat.beq x y
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true e) h
      by_cases h2 : y < x
      · simp [h, hb, h2, Nat.blt_eq.mpr h2]
      · have : Nat.blt y x = false := by
          cases e : Nat.blt y x
          · rfl
          · exact absurd (Nat.blt_eq.mp e) h2
        simp [h, hb, h2, this]

theorem req_sub : subS 40000 (msortF 15 reqKeysLit) (msortF 12 baseKeysLit)=true := by
  rw [← subG_eq, ← msortG_eq, ← msortG_eq]; decide +kernel

end ConvexUnfolding.SectionI.Val
