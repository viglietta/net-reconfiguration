module

public import ConvexUnfolding.Nets.Fibers.FwdCert
public import ConvexUnfolding.Development.LinearFeasibility
public import ConvexUnfolding.Development.TriangleDecision

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The six edge lines are complete for two triangles (`TriSAT` proved)

COMPLETE_PROOF Remark 2.13a: for two counterclockwise triangles, if none of the six
edge lines separates them weakly (`¬ EdgeSeparated s t`), their open interiors meet. Here this is
proved over `Rat` by Helly's theorem for strict half-planes in the plane, proved from Radon's
lemma for four points (explicit affine dependences: the four cofactor orientations, and for
collinear points the coordinate differences):
* every three of the six strict edge inequalities are satisfiable, because three of them contain
  at most one edge of one of the triangles, say an edge `M` of `t`; `M` does not separate, so
  some corner of `s` lies strictly inside `M`, and an interior point of `s` close to that corner
  satisfies all three edges of `s` and `M`;
* by Helly (induction on the number of constraints, Radon step on the first four) all six are
  satisfiable; a common solution is a common interior point.

No Fourier–Motzkin certificate is needed (the route of the design notes FIB4c.6 (1) was
replaced by this shorter one).

Proved (only `propext`, `Classical.choice`, `Quot.sound`):
* `radon4`: Radon's lemma for four points of `ℚ²` (two convex combinations with disjoint supports
  and equal value);
* `helly`: Helly for strict affine inequalities `0 < eval2 (f j) x y` indexed by a duplicate-free
  index list, from all sublists of length `≤ 3`;
* `common_interior_of_not_edgeSeparated`: `Counterclockwise s → Counterclockwise t →
  ¬ EdgeSeparated s t → ∃ p, Interior s p ∧ Interior t p`;
* `interiorsDisjoint_iff_edgeSeparated` (with the inherited soundness direction);
* `triSAT : FwdK.TriSAT` — the named hypothesis of `FwdK.rej_overlap`, `FwdA.uaForward_of_lemmas`
  is discharged.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdT

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.LinearFeasibility
open ConvexUnfolding.TriangleDecision

/-! ## Radon's lemma for four points -/

/-- An affine dependence of four points gives a Radon partition. -/
theorem radon_of_dep (x1 y1 x2 y2 x3 y3 x4 y4 m1 m2 m3 m4 : Rat)
    (hne : ¬ (m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0)) (hs : m1 + m2 + m3 + m4 = 0)
    (hx : m1*x1 + m2*x2 + m3*x3 + m4*x4 = 0) (hy : m1*y1 + m2*y2 + m3*y3 + m4*y4 = 0) :
    ∃ a1 a2 a3 a4 b1 b2 b3 b4 : Rat, 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4 ∧
      0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3 ∧ 0 ≤ b4 ∧ a1+a2+a3+a4 = 1 ∧ b1+b2+b3+b4 = 1 ∧
      a1*b1 = 0 ∧ a2*b2 = 0 ∧ a3*b3 = 0 ∧ a4*b4 = 0 ∧
      a1*x1 + a2*x2 + a3*x3 + a4*x4 = b1*x1 + b2*x2 + b3*x3 + b4*x4 ∧
      a1*y1 + a2*y2 + a3*y3 + a4*y4 = b1*y1 + b2*y2 + b3*y3 + b4*y4 := by
  let P : Rat → Rat := fun m => if 0 ≤ m then m else 0
  have hP : ∀ m, 0 ≤ P m ∧ 0 ≤ P m - m ∧ P m * (P m - m) = 0 := by
    intro m
    simp only [P]
    split <;> exact ⟨by grind, by grind, by grind⟩
  have hPm : ∀ m, m ≤ P m := by
    intro m; simp only [P]; split <;> grind
  obtain ⟨p1, n1, z1⟩ := hP m1
  obtain ⟨p2, n2, z2⟩ := hP m2
  obtain ⟨p3, n3, z3⟩ := hP m3
  obtain ⟨p4, n4, z4⟩ := hP m4
  have q1 := hPm m1
  have q2 := hPm m2
  have q3 := hPm m3
  have q4 := hPm m4
  generalize P m1 = P1 at *
  generalize P m2 = P2 at *
  generalize P m3 = P3 at *
  generalize P m4 = P4 at *
  have hM : 0 < P1 + P2 + P3 + P4 := by
    apply Classical.byContradiction; intro hn
    have e1 : P1 = 0 := by grind
    have e2 : P2 = 0 := by grind
    have e3 : P3 = 0 := by grind
    have e4 : P4 = 0 := by grind
    subst e1 e2 e3 e4
    apply hne; grind
  generalize hMd : P1 + P2 + P3 + P4 = M at hM
  have hMi : M * M⁻¹ = 1 := Rat.mul_inv_cancel M (by grind)
  have hi0 : 0 ≤ M⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hM)
  refine ⟨M⁻¹*P1, M⁻¹*P2, M⁻¹*P3, M⁻¹*P4, M⁻¹*(P1-m1), M⁻¹*(P2-m2), M⁻¹*(P3-m3), M⁻¹*(P4-m4),
    Rat.mul_nonneg hi0 p1, Rat.mul_nonneg hi0 p2, Rat.mul_nonneg hi0 p3, Rat.mul_nonneg hi0 p4,
    Rat.mul_nonneg hi0 n1, Rat.mul_nonneg hi0 n2, Rat.mul_nonneg hi0 n3, Rat.mul_nonneg hi0 n4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : M⁻¹*P1 + M⁻¹*P2 + M⁻¹*P3 + M⁻¹*P4 = M⁻¹ * M := by rw [← hMd]; grind
    rw [this, Rat.mul_comm]; exact hMi
  · have : M⁻¹*(P1-m1) + M⁻¹*(P2-m2) + M⁻¹*(P3-m3) + M⁻¹*(P4-m4) = M⁻¹ * M := by
      rw [← hMd]; grind
    rw [this, Rat.mul_comm]; exact hMi
  · have : M⁻¹*P1*(M⁻¹*(P1-m1)) = M⁻¹*M⁻¹*(P1*(P1-m1)) := by grind
    rw [this, z1, Rat.mul_zero]
  · have : M⁻¹*P2*(M⁻¹*(P2-m2)) = M⁻¹*M⁻¹*(P2*(P2-m2)) := by grind
    rw [this, z2, Rat.mul_zero]
  · have : M⁻¹*P3*(M⁻¹*(P3-m3)) = M⁻¹*M⁻¹*(P3*(P3-m3)) := by grind
    rw [this, z3, Rat.mul_zero]
  · have : M⁻¹*P4*(M⁻¹*(P4-m4)) = M⁻¹*M⁻¹*(P4*(P4-m4)) := by grind
    rw [this, z4, Rat.mul_zero]
  · have : (M⁻¹*P1*x1 + M⁻¹*P2*x2 + M⁻¹*P3*x3 + M⁻¹*P4*x4) -
        (M⁻¹*(P1-m1)*x1 + M⁻¹*(P2-m2)*x2 + M⁻¹*(P3-m3)*x3 + M⁻¹*(P4-m4)*x4) =
        M⁻¹ * (m1*x1 + m2*x2 + m3*x3 + m4*x4) := by grind
    rw [hx, Rat.mul_zero] at this; grind
  · have : (M⁻¹*P1*y1 + M⁻¹*P2*y2 + M⁻¹*P3*y3 + M⁻¹*P4*y4) -
        (M⁻¹*(P1-m1)*y1 + M⁻¹*(P2-m2)*y2 + M⁻¹*(P3-m3)*y3 + M⁻¹*(P4-m4)*y4) =
        M⁻¹ * (m1*y1 + m2*y2 + m3*y3 + m4*y4) := by grind
    rw [hy, Rat.mul_zero] at this; grind

/-- Four points of `ℚ²` are affinely dependent (explicit coefficients). -/
theorem dep4 (x1 y1 x2 y2 x3 y3 x4 y4 : Rat) :
    ∃ m1 m2 m3 m4 : Rat, ¬ (m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0) ∧ m1 + m2 + m3 + m4 = 0 ∧
      m1*x1 + m2*x2 + m3*x3 + m4*x4 = 0 ∧ m1*y1 + m2*y2 + m3*y3 + m4*y4 = 0 := by
  -- cofactors: m_k = ± orient of the other three points
  let o : Rat → Rat → Rat → Rat → Rat → Rat → Rat := fun ax ay bx by_ cx cy =>
    (bx-ax)*(cy-ay) - (by_-ay)*(cx-ax)
  by_cases hc : o x2 y2 x3 y3 x4 y4 = 0 ∧ o x1 y1 x3 y3 x4 y4 = 0 ∧ o x1 y1 x2 y2 x4 y4 = 0 ∧
      o x1 y1 x2 y2 x3 y3 = 0
  · obtain ⟨_, _, _, h123⟩ := hc
    simp only [o] at h123
    by_cases hx : x2 - x3 = 0 ∧ x3 - x1 = 0 ∧ x1 - x2 = 0
    · by_cases hy : y2 - y3 = 0 ∧ y3 - y1 = 0 ∧ y1 - y2 = 0
      · refine ⟨1, -1, 0, 0, by grind, by grind, by grind, by grind⟩
      · refine ⟨y2 - y3, y3 - y1, y1 - y2, 0, by grind, by grind, by grind, by grind⟩
    · refine ⟨x2 - x3, x3 - x1, x1 - x2, 0, by grind, by grind, by grind, by grind⟩
  · refine ⟨o x2 y2 x3 y3 x4 y4, -o x1 y1 x3 y3 x4 y4, o x1 y1 x2 y2 x4 y4, -o x1 y1 x2 y2 x3 y3,
      by grind, ?_, ?_, ?_⟩ <;> (simp only [o]; grind)

/-- **Radon's lemma** for four points of `ℚ²`. -/
theorem radon4 (x1 y1 x2 y2 x3 y3 x4 y4 : Rat) :
    ∃ a1 a2 a3 a4 b1 b2 b3 b4 : Rat, 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4 ∧
      0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3 ∧ 0 ≤ b4 ∧ a1+a2+a3+a4 = 1 ∧ b1+b2+b3+b4 = 1 ∧
      a1*b1 = 0 ∧ a2*b2 = 0 ∧ a3*b3 = 0 ∧ a4*b4 = 0 ∧
      a1*x1 + a2*x2 + a3*x3 + a4*x4 = b1*x1 + b2*x2 + b3*x3 + b4*x4 ∧
      a1*y1 + a2*y2 + a3*y3 + a4*y4 = b1*y1 + b2*y2 + b3*y3 + b4*y4 := by
  obtain ⟨m1, m2, m3, m4, hne, hs, hx, hy⟩ := dep4 x1 y1 x2 y2 x3 y3 x4 y4
  exact radon_of_dep x1 y1 x2 y2 x3 y3 x4 y4 m1 m2 m3 m4 hne hs hx hy

/-! ## Helly's theorem for strict half-planes -/

/-- The index list `S` of the constraint family `f` is simultaneously satisfiable. -/
def FeasIdx (f : Nat → Two Rat) (S : List Nat) : Prop :=
  ∃ x y : Rat, ∀ j ∈ S, 0 < eval2 (f j) x y

theorem eval2_comb (q : Two Rat) (a1 a2 a3 a4 x1 y1 x2 y2 x3 y3 x4 y4 : Rat)
    (hs : a1 + a2 + a3 + a4 = 1) :
    eval2 q (a1*x1 + a2*x2 + a3*x3 + a4*x4) (a1*y1 + a2*y2 + a3*y3 + a4*y4) =
      a1 * eval2 q x1 y1 + a2 * eval2 q x2 y2 + a3 * eval2 q x3 y3 + a4 * eval2 q x4 y4 := by
  show q.a*(a1*x1 + a2*x2 + a3*x3 + a4*x4) + q.b*(a1*y1 + a2*y2 + a3*y3 + a4*y4) + q.c =
    a1 * (q.a*x1 + q.b*y1 + q.c) + a2 * (q.a*x2 + q.b*y2 + q.c) + a3 * (q.a*x3 + q.b*y3 + q.c) +
      a4 * (q.a*x4 + q.b*y4 + q.c)
  have : q.c = (a1 + a2 + a3 + a4) * q.c := by rw [hs, Rat.one_mul]
  grind

theorem pos_comb (a1 a2 a3 a4 E1 E2 E3 E4 : Rat) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (h4 : 0 ≤ a4) (hs : a1 + a2 + a3 + a4 = 1) (k1 : a1 = 0 ∨ 0 < E1) (k2 : a2 = 0 ∨ 0 < E2)
    (k3 : a3 = 0 ∨ 0 < E3) (k4 : a4 = 0 ∨ 0 < E4) : 0 < a1*E1 + a2*E2 + a3*E3 + a4*E4 := by
  have t : ∀ a E : Rat, 0 ≤ a → (a = 0 ∨ 0 < E) → 0 ≤ a*E ∧ (0 < a → 0 < a*E) := by
    intro a E ha hk
    rcases hk with rfl | hE
    · exact ⟨by rw [Rat.zero_mul]; exact Rat.le_refl, fun h => absurd h (by grind)⟩
    · exact ⟨Rat.mul_nonneg ha (Rat.le_of_lt hE), fun h => Rat.mul_pos h hE⟩
  obtain ⟨u1, v1⟩ := t a1 E1 h1 k1
  obtain ⟨u2, v2⟩ := t a2 E2 h2 k2
  obtain ⟨u3, v3⟩ := t a3 E3 h3 k3
  obtain ⟨u4, v4⟩ := t a4 E4 h4 k4
  by_cases g1 : 0 < a1
  · have := v1 g1; grind
  by_cases g2 : 0 < a2
  · have := v2 g2; grind
  by_cases g3 : 0 < a3
  · have := v3 g3; grind
  have g4 : 0 < a4 := by grind
  have := v4 g4; grind

/-- **Radon step**: if a duplicate-free index list of length `≥ 4` is satisfiable after deleting
any one index, it is satisfiable. -/
theorem helly_step (f : Nat → Two Rat) (i1 i2 i3 i4 : Nat) (rest : List Nat)
    (hnd : (i1 :: i2 :: i3 :: i4 :: rest).Nodup)
    (h : ∀ i ∈ (i1 :: i2 :: i3 :: i4 :: rest), FeasIdx f ((i1 :: i2 :: i3 :: i4 :: rest).erase i)) :
    FeasIdx f (i1 :: i2 :: i3 :: i4 :: rest) := by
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
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    grind
  obtain ⟨x1, y1, f1⟩ := h i1 m1
  obtain ⟨x2, y2, f2⟩ := h i2 m2
  obtain ⟨x3, y3, f3⟩ := h i3 m3
  obtain ⟨x4, y4, f4⟩ := h i4 m4
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, hsa, hsb,
    z1, z2, z3, z4, ex, ey⟩ := radon4 x1 y1 x2 y2 x3 y3 x4 y4
  refine ⟨a1*x1 + a2*x2 + a3*x3 + a4*x4, a1*y1 + a2*y2 + a3*y3 + a4*y4, ?_⟩
  intro j hj
  have E : ∀ k : Nat, ∀ xk yk : Rat, (∀ j' ∈ S.erase k, 0 < eval2 (f j') xk yk) → j ≠ k →
      0 < eval2 (f j) xk yk := fun k xk yk hk hne => hk j ((List.mem_erase_of_ne hne).mpr hj)
  have ea := eval2_comb (f j) a1 a2 a3 a4 x1 y1 x2 y2 x3 y3 x4 y4 hsa
  have eb := eval2_comb (f j) b1 b2 b3 b4 x1 y1 x2 y2 x3 y3 x4 y4 hsb
  rw [← ex, ← ey] at eb
  have zz : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun a b h => Rat.mul_eq_zero.mp h
  by_cases j1 : j = i1
  · rcases zz a1 b1 z1 with h0 | h0
    · rw [ea]; exact pos_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa (Or.inl h0)
        (Or.inr (E i2 x2 y2 f2 (by grind))) (Or.inr (E i3 x3 y3 f3 (by grind)))
        (Or.inr (E i4 x4 y4 f4 (by grind)))
    · rw [eb]; exact pos_comb _ _ _ _ _ _ _ _ hb1 hb2 hb3 hb4 hsb (Or.inl h0)
        (Or.inr (E i2 x2 y2 f2 (by grind))) (Or.inr (E i3 x3 y3 f3 (by grind)))
        (Or.inr (E i4 x4 y4 f4 (by grind)))
  by_cases j2 : j = i2
  · rcases zz a2 b2 z2 with h0 | h0
    · rw [ea]; exact pos_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inl h0) (Or.inr (E i3 x3 y3 f3 (by grind)))
        (Or.inr (E i4 x4 y4 f4 (by grind)))
    · rw [eb]; exact pos_comb _ _ _ _ _ _ _ _ hb1 hb2 hb3 hb4 hsb
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inl h0) (Or.inr (E i3 x3 y3 f3 (by grind)))
        (Or.inr (E i4 x4 y4 f4 (by grind)))
  by_cases j3 : j = i3
  · rcases zz a3 b3 z3 with h0 | h0
    · rw [ea]; exact pos_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inr (E i2 x2 y2 f2 (by grind))) (Or.inl h0)
        (Or.inr (E i4 x4 y4 f4 (by grind)))
    · rw [eb]; exact pos_comb _ _ _ _ _ _ _ _ hb1 hb2 hb3 hb4 hsb
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inr (E i2 x2 y2 f2 (by grind))) (Or.inl h0)
        (Or.inr (E i4 x4 y4 f4 (by grind)))
  by_cases j4 : j = i4
  · rcases zz a4 b4 z4 with h0 | h0
    · rw [ea]; exact pos_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inr (E i2 x2 y2 f2 (by grind)))
        (Or.inr (E i3 x3 y3 f3 (by grind))) (Or.inl h0)
    · rw [eb]; exact pos_comb _ _ _ _ _ _ _ _ hb1 hb2 hb3 hb4 hsb
        (Or.inr (E i1 x1 y1 f1 (by grind))) (Or.inr (E i2 x2 y2 f2 (by grind)))
        (Or.inr (E i3 x3 y3 f3 (by grind))) (Or.inl h0)
  rw [ea]
  exact pos_comb _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 hsa (Or.inr (E i1 x1 y1 f1 j1))
    (Or.inr (E i2 x2 y2 f2 j2)) (Or.inr (E i3 x3 y3 f3 j3)) (Or.inr (E i4 x4 y4 f4 j4))

/-- **Helly's theorem** for strict affine inequalities in the plane: a duplicate-free index list
all of whose sublists (as sets) of length `≤ 3` are satisfiable is satisfiable. -/
theorem helly (f : Nat → Two Rat) : ∀ n : Nat, ∀ S : List Nat, S.length ≤ n → S.Nodup →
    (∀ T : List Nat, T.length ≤ 3 → (∀ j ∈ T, j ∈ S) → FeasIdx f T) → FeasIdx f S := by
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
      apply helly_step f i1 i2 i3 i4 rest hnd
      intro i hi
      apply ih
      · rw [List.length_erase_of_mem hi]; simp only [List.length_cons] at hl ⊢; omega
      · exact hnd.erase i
      · intro T hT hTS
        exact h T hT (fun j hj => List.mem_of_mem_erase (hTS j hj))

/-! ## Two triangles -/

/-- The six edge constraints of `TriangleDecision.constraints`, by index. -/
def cf (s t : Triangle Rat) : Nat → Two Rat
  | 0 => edge s.a s.b
  | 1 => edge s.b s.c
  | 2 => edge s.c s.a
  | 3 => edge t.a t.b
  | 4 => edge t.b t.c
  | _ => edge t.c t.a

theorem eval_cf_edge (u v : Point Rat) (x y : Rat) : eval2 (edge u v) x y = orient u v (x, y) :=
  eval_edge u v (x, y)

/-- A positive weight triple with a positive combination, given a positive first value. -/
theorem near (Ga Gb Gc : Rat) (h : 0 < Ga) :
    ∃ α β γ : Rat, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ 0 < α*Ga + β*Gb + γ*Gc := by
  by_cases hS : 0 ≤ Gb + Gc
  · refine ⟨1/2, 1/4, 1/4, by grind, by grind, by grind, by grind, ?_⟩
    grind
  · have hD : 0 < 4*Ga - 2*(Gb+Gc) := by grind
    have hi : 0 < (4*Ga - 2*(Gb+Gc))⁻¹ := Rat.inv_pos.mpr hD
    have hm : (4*Ga - 2*(Gb+Gc)) * (4*Ga - 2*(Gb+Gc))⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    generalize (4*Ga - 2*(Gb+Gc))⁻¹ = r at hi hm
    have he : 0 < Ga * r := Rat.mul_pos h hi
    -- ε = Ga·r, 4ε·Ga − 2ε·(Gb+Gc) = Ga
    have key : 4*(Ga*r)*Ga - 2*(Ga*r)*(Gb+Gc) = Ga := by
      have : 4*(Ga*r)*Ga - 2*(Ga*r)*(Gb+Gc) = Ga * ((4*Ga - 2*(Gb+Gc)) * r) := by grind
      rw [this, hm, Rat.mul_one]
    have hε : Ga * r < 1/2 := by
      apply Classical.byContradiction; intro hn
      have h1 : 1/2 ≤ Ga * r := by grind
      have : (1/2) * (4*Ga - 2*(Gb+Gc)) ≤ (Ga*r) * (4*Ga - 2*(Gb+Gc)) :=
        Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hD)
      grind
    refine ⟨1 - 2*(Ga*r), Ga*r, Ga*r, by grind, he, he, by grind, ?_⟩
    have : (1 - 2*(Ga*r))*Ga + (Ga*r)*Gb + (Ga*r)*Gc = Ga - (2*(Ga*r)*Ga - (Ga*r)*(Gb+Gc)) := by
      grind
    rw [this]
    have : 2*(Ga*r)*Ga - (Ga*r)*(Gb+Gc) = Ga/2 := by grind
    rw [this]; grind

/-- An interior point of `s` on the inner side of a line that has a corner of `s` strictly on
its inner side. -/
theorem interior_inside (s : Triangle Rat) (u v : Point Rat)
    (h : ¬ ExteriorCorners u v s) : ∃ p, Interior s p ∧ 0 < orient u v p := by
  have hc : 0 < orient u v s.a ∨ 0 < orient u v s.b ∨ 0 < orient u v s.c := by
    unfold ExteriorCorners at h; grind
  rcases hc with hc | hc | hc
  · obtain ⟨α, β, γ, h1, h2, h3, h4, h5⟩ := near _ (orient u v s.b) (orient u v s.c) hc
    refine ⟨combination s α β γ, ⟨α, β, γ, h1, h2, h3, h4, rfl⟩, ?_⟩
    rw [orient_combination u v s α β γ h4]; exact h5
  · obtain ⟨β, γ, α, h1, h2, h3, h4, h5⟩ := near _ (orient u v s.c) (orient u v s.a) hc
    refine ⟨combination s α β γ, ⟨α, β, γ, h3, h1, h2, by grind, rfl⟩, ?_⟩
    rw [orient_combination u v s α β γ (by grind)]; grind
  · obtain ⟨γ, α, β, h1, h2, h3, h4, h5⟩ := near _ (orient u v s.a) (orient u v s.b) hc
    refine ⟨combination s α β γ, ⟨α, β, γ, h2, h3, h1, by grind, rfl⟩, ?_⟩
    rw [orient_combination u v s α β γ (by grind)]; grind

/-- The centroid of a counterclockwise triangle is interior. -/
theorem interior_centroid (s : Triangle Rat) : Interior s (combination s (1/3) (1/3) (1/3)) :=
  ⟨1/3, 1/3, 1/3, by grind, by grind, by grind, by grind, rfl⟩

/-- Every list of at most three indices `< 6` contains at most one index of one triangle. -/
theorem small_split (T : List Nat) (hl : T.length ≤ 3) (hr : ∀ j ∈ T, j < 6) :
    (∃ m, 3 ≤ m ∧ m < 6 ∧ ∀ j ∈ T, j < 3 ∨ j = m) ∨ (∃ i, i < 3 ∧ ∀ j ∈ T, (3 ≤ j ∧ j < 6) ∨ j = i) := by
  match T, hl, hr with
  | [], _, _ => exact Or.inl ⟨3, by omega, by omega, by simp⟩
  | [a], _, hr =>
    have ha := hr a (by simp)
    by_cases h : a < 3
    · exact Or.inl ⟨3, by omega, by omega, by simp; omega⟩
    · exact Or.inl ⟨a, by omega, ha, by simp⟩
  | [a, b], _, hr =>
    have ha := hr a (by simp)
    have hb := hr b (by simp)
    by_cases h : a < 3
    · by_cases h' : b < 3
      · exact Or.inl ⟨3, by omega, by omega, by simp; omega⟩
      · exact Or.inl ⟨b, by omega, hb, by simp; omega⟩
    · exact Or.inr ⟨if b < 3 then b else 0, by split <;> omega, by simp; split <;> omega⟩
  | [a, b, c], _, hr =>
    have ha := hr a (by simp)
    have hb := hr b (by simp)
    have hc := hr c (by simp)
    by_cases g : (3 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 3 ≤ c) ∨ (3 ≤ b ∧ 3 ≤ c)
    · rcases g with g | g | g
      · exact Or.inr ⟨if c < 3 then c else 0, by split <;> omega, by simp; split <;> omega⟩
      · exact Or.inr ⟨if b < 3 then b else 0, by split <;> omega, by simp; split <;> omega⟩
      · exact Or.inr ⟨if a < 3 then a else 0, by split <;> omega, by simp; split <;> omega⟩
    · by_cases h1 : 3 ≤ a
      · exact Or.inl ⟨a, h1, ha, by simp; omega⟩
      by_cases h2 : 3 ≤ b
      · exact Or.inl ⟨b, h2, hb, by simp; omega⟩
      by_cases h3 : 3 ≤ c
      · exact Or.inl ⟨c, h3, hc, by simp; omega⟩
      exact Or.inl ⟨3, by omega, by omega, by simp; omega⟩
  | _ :: _ :: _ :: _ :: _, hl, _ => simp at hl

theorem strict_s (s t : Triangle Rat) (p : Point Rat) (h : StrictEdges s p) (j : Nat) (hj : j < 3) :
    0 < eval2 (cf s t j) p.1 p.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · show 0 < eval2 (edge s.a s.b) p.1 p.2; rw [eval_edge]; exact h1
  · show 0 < eval2 (edge s.b s.c) p.1 p.2; rw [eval_edge]; exact h2
  · show 0 < eval2 (edge s.c s.a) p.1 p.2; rw [eval_edge]; exact h3

theorem strict_t (s t : Triangle Rat) (p : Point Rat) (h : StrictEdges t p) (j : Nat) (hj : 3 ≤ j)
    (hj' : j < 6) : 0 < eval2 (cf s t j) p.1 p.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases (by omega : j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl
  · show 0 < eval2 (edge t.a t.b) p.1 p.2; rw [eval_edge]; exact h1
  · show 0 < eval2 (edge t.b t.c) p.1 p.2; rw [eval_edge]; exact h2
  · show 0 < eval2 (edge t.c t.a) p.1 p.2; rw [eval_edge]; exact h3

/-- The edge of `t` with index `m ∈ {3,4,5}` as a pair of points. -/
def tEdge (t : Triangle Rat) (m : Nat) : Point Rat × Point Rat :=
  if m = 3 then (t.a, t.b) else if m = 4 then (t.b, t.c) else (t.c, t.a)

def sEdge (s : Triangle Rat) (i : Nat) : Point Rat × Point Rat :=
  if i = 0 then (s.a, s.b) else if i = 1 then (s.b, s.c) else (s.c, s.a)

theorem cf_t (s t : Triangle Rat) (m : Nat) (h3 : 3 ≤ m) (h6 : m < 6) :
    cf s t m = edge (tEdge t m).1 (tEdge t m).2 := by
  rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl <;> rfl

theorem cf_s (s t : Triangle Rat) (i : Nat) (h3 : i < 3) :
    cf s t i = edge (sEdge s i).1 (sEdge s i).2 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl

/-- **Remark 2.13a (completeness of the six edge lines).** -/
theorem common_interior_of_not_edgeSeparated (s t : Triangle Rat) (hs : Counterclockwise s)
    (ht : Counterclockwise t) (hn : ¬ EdgeSeparated s t) : ∃ p, Interior s p ∧ Interior t p := by
  -- no single edge separates
  have nt : ∀ m, 3 ≤ m → m < 6 → ¬ ExteriorCorners (tEdge t m).1 (tEdge t m).2 s := by
    intro m h3 h6 hE; apply hn; unfold EdgeSeparated
    rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl hE)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hE))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hE))))
  have ns : ∀ i, i < 3 → ¬ ExteriorCorners (sEdge s i).1 (sEdge s i).2 t := by
    intro i h3 hE; apply hn; unfold EdgeSeparated
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact Or.inl hE
    · exact Or.inr (Or.inl hE)
    · exact Or.inr (Or.inr (Or.inl hE))
  have base : ∀ T : List Nat, T.length ≤ 3 → (∀ j ∈ T, j ∈ [0,1,2,3,4,5]) → FeasIdx (cf s t) T := by
    intro T hl hT
    have hr : ∀ j ∈ T, j < 6 := by
      intro j hj; have := hT j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    rcases small_split T hl hr with ⟨m, h3, h6, hm⟩ | ⟨i, h3, hi⟩
    · obtain ⟨p, hp, hpm⟩ := interior_inside s _ _ (nt m h3 h6)
      have hps := (interior_iff_strictEdges s p hs).mp hp
      refine ⟨p.1, p.2, fun j hj => ?_⟩
      rcases hm j hj with hj' | rfl
      · exact strict_s s t p hps j hj'
      · rw [cf_t s t j h3 h6, eval_edge]; exact hpm
    · obtain ⟨p, hp, hpi⟩ := interior_inside t _ _ (ns i h3)
      have hpt := (interior_iff_strictEdges t p ht).mp hp
      refine ⟨p.1, p.2, fun j hj => ?_⟩
      rcases hi j hj with ⟨hj3, hj6⟩ | rfl
      · exact strict_t s t p hpt j hj3 hj6
      · rw [cf_s s t j h3, eval_edge]; exact hpi
  obtain ⟨x, y, hxy⟩ := helly (cf s t) 6 [0,1,2,3,4,5] (by decide) (by decide) base
  have g : ∀ j, j < 6 → 0 < eval2 (cf s t j) x y := by
    intro j hj; apply hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have es : StrictEdges s (x, y) := by
    refine ⟨?_, ?_, ?_⟩
    · have := g 0 (by omega); rwa [show cf s t 0 = edge s.a s.b from rfl, eval_cf_edge] at this
    · have := g 1 (by omega); rwa [show cf s t 1 = edge s.b s.c from rfl, eval_cf_edge] at this
    · have := g 2 (by omega); rwa [show cf s t 2 = edge s.c s.a from rfl, eval_cf_edge] at this
  have et : StrictEdges t (x, y) := by
    refine ⟨?_, ?_, ?_⟩
    · have := g 3 (by omega); rwa [show cf s t 3 = edge t.a t.b from rfl, eval_cf_edge] at this
    · have := g 4 (by omega); rwa [show cf s t 4 = edge t.b t.c from rfl, eval_cf_edge] at this
    · have := g 5 (by omega); rwa [show cf s t 5 = edge t.c t.a from rfl, eval_cf_edge] at this
  exact ⟨(x, y), (interior_iff_strictEdges s _ hs).mpr es, (interior_iff_strictEdges t _ ht).mpr et⟩

/-- For counterclockwise triangles, interior-disjointness is exactly edge separation. -/
theorem interiorsDisjoint_iff_edgeSeparated (s t : Triangle Rat) (hs : Counterclockwise s)
    (ht : Counterclockwise t) : InteriorsDisjoint s t ↔ EdgeSeparated s t := by
  constructor
  · intro hd
    apply Classical.byContradiction; intro hn
    obtain ⟨p, h1, h2⟩ := common_interior_of_not_edgeSeparated s t hs ht hn
    exact hd p ⟨h1, h2⟩
  · exact edgeSeparated_implies_interiorsDisjoint s t hs ht

theorem not_ext_of_edgeFails (t : Triangle Rat) (u v w : Point Rat) (h : FwdK.EdgeFails t u v w) :
    ¬ ExteriorCorners u v t := by
  obtain ⟨⟨c, hc, hp⟩, _⟩ := h
  intro ⟨ha, hb, hcc⟩
  simp only [FwdK.corners3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> grind

/-- **`TriSAT` (the named hypothesis of `FwdK.rej_overlap`) holds.** -/
theorem triSAT : FwdK.TriSAT := by
  intro s t hs ht ⟨a0, a1, a2, b0, b1, b2⟩
  apply common_interior_of_not_edgeSeparated s t hs ht
  intro hE
  rcases hE with h | h | h | h | h | h
  · exact not_ext_of_edgeFails t _ _ _ a0 h
  · exact not_ext_of_edgeFails t _ _ _ a1 h
  · exact not_ext_of_edgeFails t _ _ _ a2 h
  · exact not_ext_of_edgeFails s _ _ _ b0 h
  · exact not_ext_of_edgeFails s _ _ _ b1 h
  · exact not_ext_of_edgeFails s _ _ _ b2 h

end ConvexUnfolding.SectionI.Fib.FwdT
