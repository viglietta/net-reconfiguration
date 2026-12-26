module

public import ConvexUnfolding.Nets.Fibers.FwdTri

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The weak affine half-plane version of the existing rational Radon argument

The disjoint-reference comparison needs to detect a strict edge separator
even when some edge extensions are parallel.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind ConvexUnfolding.LinearFeasibility ConvexUnfolding.SectionI.Fib.FwdT

def WeakFeasible (f : Nat → Two Rat) (S : List Nat) : Prop :=
  ∃ x y : Rat, ∀ i∈S, 0≤eval2 (f i) x y

theorem weak_comb (a b c d x y z w : Rat)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (_ : a+b+c+d=1)
    (hx : a=0 ∨ 0≤x) (hy : b=0 ∨ 0≤y) (hz : c=0 ∨ 0≤z) (hw : d=0 ∨ 0≤w) :
    0≤a*x+b*y+c*z+d*w := by
  have h (u v : Rat) (hu : 0≤u) (h : u=0 ∨ 0≤v) : 0≤u*v := by
    rcases h with rfl|h
    · simp
    · exact Rat.mul_nonneg hu h
  have := h a x ha hx
  have := h b y hb hy
  have := h c z hc hz
  have := h d w hd hw
  grind

theorem closed_helly_step (f : Nat → Two Rat) (i1 i2 i3 i4 : Nat) (rest : List Nat)
    (hnd : (i1 :: i2 :: i3 :: i4 :: rest).Nodup)
    (h : ∀ i ∈ (i1 :: i2 :: i3 :: i4 :: rest), WeakFeasible f ((i1 :: i2 :: i3 :: i4 :: rest).erase i)) :
    WeakFeasible f (i1 :: i2 :: i3 :: i4 :: rest) := by
  generalize hS : (i1 :: i2 :: i3 :: i4 :: rest) = S at *
  have m1 : i1 ∈ S := by rw [← hS]; exact List.mem_cons_self
  have m2 : i2 ∈ S := by rw [← hS]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have m3 : i3 ∈ S := by
    rw [← hS]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have m4 : i4 ∈ S := by
    rw [← hS]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have d : i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i2 ≠ i3 ∧ i2 ≠ i4 ∧ i3 ≠ i4 := by
    rw [← hS] at hnd
    simp only [List.nodup_cons, List.mem_cons, _root_.not_or] at hnd
    grind
  obtain ⟨x1, y1, f1⟩ := h i1 m1
  obtain ⟨x2, y2, f2⟩ := h i2 m2
  obtain ⟨x3, y3, f3⟩ := h i3 m3
  obtain ⟨x4, y4, f4⟩ := h i4 m4
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, hsa, hsb,
    z1, z2, z3, z4, ex, ey⟩ := radon4 x1 y1 x2 y2 x3 y3 x4 y4
  refine ⟨a1*x1 + a2*x2 + a3*x3 + a4*x4, a1*y1 + a2*y2 + a3*y3 + a4*y4, ?_⟩
  intro j hj
  have E : ∀ k : Nat, ∀ xk yk : Rat, (∀ j' ∈ S.erase k, 0 ≤ eval2 (f j') xk yk) → j ≠ k →
      0 ≤ eval2 (f j) xk yk := fun k xk yk hk hne => hk j ((List.mem_erase_of_ne hne).mpr hj)
  have ea := eval2_comb (f j) a1 a2 a3 a4 x1 y1 x2 y2 x3 y3 x4 y4 hsa
  have eb := eval2_comb (f j) b1 b2 b3 b4 x1 y1 x2 y2 x3 y3 x4 y4 hsb
  rw [← ex, ← ey] at eb
  have zz : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun a b h => Rat.mul_eq_zero.mp h
  by_cases j1 : j = i1
  · rcases zz a1 b1 z1 with h0 | h0
    · rw [ea]; exact weak_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa (Or.inl h0)
        (Or.inr (E i2 x2 y2 f2 (by grind))) (Or.inr (E i3 x3 y3 f3 (by grind)))
        (Or.inr (E i4 x4 y4 f4 (by grind)))
    · rw [eb]; exact weak_comb _ _ _ _ _ _ _ _ hb1 hb2 hb3 hb4 hsb (Or.inl h0)
        (Or.inr (E i2 x2 y2 f2 (by grind))) (Or.inr (E i3 x3 y3 f3 (by grind)))
        (Or.inr (E i4 x4 y4 f4 (by grind)))
  by_cases j2 : j = i2
  · rcases zz a2 b2 z2 with h0 | h0
    · rw [ea]; exact weak_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inl h0) (Or.inr (E i3 x3 y3 f3 (by grind)))
        (Or.inr (E i4 x4 y4 f4 (by grind)))
    · rw [eb]; exact weak_comb _ _ _ _ _ _ _ _ hb1 hb2 hb3 hb4 hsb
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inl h0) (Or.inr (E i3 x3 y3 f3 (by grind)))
        (Or.inr (E i4 x4 y4 f4 (by grind)))
  by_cases j3 : j = i3
  · rcases zz a3 b3 z3 with h0 | h0
    · rw [ea]; exact weak_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inr (E i2 x2 y2 f2 (by grind))) (Or.inl h0)
        (Or.inr (E i4 x4 y4 f4 (by grind)))
    · rw [eb]; exact weak_comb _ _ _ _ _ _ _ _ hb1 hb2 hb3 hb4 hsb
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inr (E i2 x2 y2 f2 (by grind))) (Or.inl h0)
        (Or.inr (E i4 x4 y4 f4 (by grind)))
  by_cases j4 : j = i4
  · rcases zz a4 b4 z4 with h0 | h0
    · rw [ea]; exact weak_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inr (E i2 x2 y2 f2 (by grind)))
        (Or.inr (E i3 x3 y3 f3 (by grind))) (Or.inl h0)
    · rw [eb]; exact weak_comb _ _ _ _ _ _ _ _ hb1 hb2 hb3 hb4 hsb
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inr (E i2 x2 y2 f2 (by grind)))
        (Or.inr (E i3 x3 y3 f3 (by grind))) (Or.inl h0)
  rw [ea]
  exact weak_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa (Or.inr (E i1 x1 y1 f1 j1))
    (Or.inr (E i2 x2 y2 f2 j2)) (Or.inr (E i3 x3 y3 f3 j3)) (Or.inr (E i4 x4 y4 f4 j4))

/-- **Helly’s theorem** for weak affine inequalities in the plane: a duplicate-free index list
all of whose sublists (as sets) of length `≤ 3` are satisfiable is satisfiable. -/
theorem closed_helly (f : Nat → Two Rat) : ∀ n : Nat, ∀ S : List Nat, S.length ≤ n → S.Nodup →
    (∀ T : List Nat, T.length ≤ 3 → (∀ j ∈ T, j ∈ S) → WeakFeasible f T) → WeakFeasible f S := by
  intro n
  induction n with
  | zero =>
    intro S hl _ h
    exact h S (by omega) (fun j hj => hj)
  | succ n ih =>
    intro S hl hnd h
    match S, hl, hnd, h with
    | [], _, _, h => exact h [] (by simp) (fun j hj => hj)
    | [a], _, _, h => exact h [a] (by simp) (fun j hj => hj)
    | [a, b], _, _, h => exact h [a, b] (by simp) (fun j hj => hj)
    | [a, b, c], _, _, h => exact h [a, b, c] (by simp) (fun j hj => hj)
    | i1 :: i2 :: i3 :: i4 :: rest, hl, hnd, h =>
      apply closed_helly_step f i1 i2 i3 i4 rest hnd
      intro i hi
      apply ih
      · rw [List.length_erase_of_mem hi]; simp only [List.length_cons] at hl ⊢; omega
      · exact hnd.erase i
      · intro T hT hTS
        exact h T hT (fun j hj => List.mem_of_mem_erase (hTS j hj))

#print axioms closed_helly
end ConvexUnfolding.SectionK.ExteriorSAT
