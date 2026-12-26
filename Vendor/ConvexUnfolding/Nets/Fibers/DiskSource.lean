module

public import ConvexUnfolding.Nets.Fibers.CutHolonomy

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Disk data of the source patch, for every number `N` of sources

The source patch of the body with `N` sources consists of the full-mesh faces `f ≤ 2N`,
`SourcePatchLabels.gen 2 285 N f` (`ExteriorMesh.srcFaces_getD`): with `A_k = 285 + k`,
`P_k = A_{k−1}` (`P_0 = X_2 = 2`):
`2k ↦ (P_k, 0, A_k)`, `2k+1 ↦ (1, P_k, A_k)`, `2N ↦ (0, 1, A_{N−1})`.
Read cyclically these triples are consistently oriented (each directed edge in one face); in the
layout of the sources (`(O_x, y_k)`, `y_k` decreasing, `X_0 = (0,0)`, `X_1 = (1,0)`) they are
counterclockwise.

Definitions:
* `lfP N rest a b`: the face (full-mesh index) containing the directed edge `a → b` of the source
  patch, closed form; `rest a b` for the other directed edges (fixed part, not used here);
* `prevS v`, `nbS N v`: the counterclockwise neighbour list of the source `v`:
  `[P_k, X_0, A_{k+1}, X_1]` (interior) and `[P_{N−1}, X_0, X_1]` (terminal).

Proved, for every `N` and every source `v = 285 + k`, `k < N`:
* `lfP_src_face`: `lfP` returns a source face (`≤ 2N`) for each star edge;
* `nbS_nodup`, `cyc_src` (**`Hol.Cyclic`: the star of every source is closed**),
  `sym_src` (consecutive sources are mutual neighbours), `root_mem_nbS` (`X_0, X_1 ∈ nbS`),
  `not_src_root`;
* `star_faces`: the value of `lfP` on every edge of the star (the explicit face indices),
  so that the corner bindings of a cut face can be read from `gen`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.DS

open ConvexUnfolding.SectionI.Fib.Hol

/-- `a = A_k` is a source: the face on the left of `a → b`. -/
def lfFrom (N : Nat) (rest : Nat → Nat → Nat) (a b : Nat) : Nat :=
  if b = 1 then 2*(a-285)+1
  else if b = 0 then (if a - 284 < N then 2*(a-284) else 2*N)
  else if b = a + 1 then (if b < 285 + N then 2*(b-285)+1 else rest a b)
  else if b + 1 = a then 2*(a-285)
  else if b = 2 then (if a = 285 then 0 else rest a b)
  else rest a b

/-- `b = A_k` is a source and `a` is not: the face on the left of `a → b`. -/
def lfTo (N : Nat) (rest : Nat → Nat → Nat) (a b : Nat) : Nat :=
  if a = 0 then 2*(b-285)
  else if a = 1 then (if b - 284 < N then 2*(b-284)+1 else 2*N)
  else if a = 2 then (if b = 285 then 1 else rest a b)
  else rest a b

/-- Face on the left of the directed source-patch edge `a → b` (full-mesh index `≤ 2N`). -/
def lfP (N : Nat) (rest : Nat → Nat → Nat) (a b : Nat) : Nat :=
  if 285 ≤ a ∧ a < 285 + N then lfFrom N rest a b
  else if 285 ≤ b ∧ b < 285 + N then lfTo N rest a b
  else if a = 0 ∧ b = 1 then 2*N
  else rest a b

/-- The previous vertex of the source chain `X_2, A_0, A_1, …`. -/
def prevS (v : Nat) : Nat := if v = 285 then 2 else v - 1

/-- Counterclockwise neighbours of the source `v`. -/
def nbS (N v : Nat) : List Nat := if v + 1 < 285 + N then [prevS v, 0, v+1, 1] else [prevS v, 0, 1]

theorem sf1 (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) : lfP N rest 0 (285+k) = 2*k := by
  unfold lfP lfTo; repeat' split
  all_goals omega
theorem sf2 (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) : lfP N rest (285+k) 1 = 2*k+1 := by
  unfold lfP lfFrom; repeat' split
  all_goals omega
theorem sf3 (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) :
    lfP N rest (285+k) 0 = (if k+1 < N then 2*(k+1) else 2*N) := by
  unfold lfP lfFrom; repeat' split
  all_goals omega
theorem sf4 (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) :
    lfP N rest 1 (285+k) = (if k+1 < N then 2*(k+1)+1 else 2*N) := by
  unfold lfP lfTo; repeat' split
  all_goals omega
theorem sf5 (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) :
    lfP N rest (285+k) (prevS (285+k)) = 2*k := by
  unfold prevS; split
  · unfold lfP lfFrom; repeat' split
    all_goals omega
  · unfold lfP lfFrom; repeat' split
    all_goals omega
theorem sf6 (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) :
    lfP N rest (prevS (285+k)) (285+k) = 2*k+1 := by
  unfold prevS; split
  · unfold lfP lfTo; repeat' split
    all_goals omega
  · unfold lfP lfFrom; repeat' split
    all_goals omega
theorem sf7 (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k + 1 < N) :
    lfP N rest (285+k) (285+k+1) = 2*(k+1)+1 := by
  unfold lfP lfFrom; repeat' split
  all_goals omega
theorem sf8 (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k + 1 < N) :
    lfP N rest (285+k+1) (285+k) = 2*(k+1) := by
  unfold lfP lfFrom; repeat' split
  all_goals omega

/-- The value of `lfP` on every edge of the star of the source `285 + k`. -/
theorem star_faces (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) :
    lfP N rest 0 (285+k) = 2*k ∧ lfP N rest (285+k) 1 = 2*k+1 ∧
    lfP N rest (285+k) 0 = (if k+1 < N then 2*(k+1) else 2*N) ∧
    lfP N rest 1 (285+k) = (if k+1 < N then 2*(k+1)+1 else 2*N) ∧
    lfP N rest (285+k) (prevS (285+k)) = 2*k ∧ lfP N rest (prevS (285+k)) (285+k) = 2*k+1 ∧
    (k+1 < N → lfP N rest (285+k) (285+k+1) = 2*(k+1)+1 ∧ lfP N rest (285+k+1) (285+k) = 2*(k+1)) :=
  ⟨sf1 N rest k hk, sf2 N rest k hk, sf3 N rest k hk, sf4 N rest k hk, sf5 N rest k hk, sf6 N rest k hk,
    fun h => ⟨sf7 N rest k h, sf8 N rest k h⟩⟩

theorem lfP_src_face (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) (w : Nat)
    (hw : w ∈ nbS N (285+k)) : lfP N rest (285+k) w ≤ 2*N ∧ lfP N rest w (285+k) ≤ 2*N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := star_faces N rest k hk
  unfold nbS at hw
  split at hw
  · have h7' := h7 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [h5, h6]; omega
    · rw [h3, h1]; constructor <;> (try split) <;> omega
    · rw [h7'.1, h7'.2]; omega
    · rw [h2, h4]; constructor <;> (try split) <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · rw [h5, h6]; omega
    · rw [h3, h1]; constructor <;> (try split) <;> omega
    · rw [h2, h4]; constructor <;> (try split) <;> omega

theorem nbS_nodup (N k : Nat) : (nbS N (285+k)).Nodup := by
  have hp : prevS (285+k) = 2 ∨ (prevS (285+k) = 284+k ∧ 1 ≤ k) := by unfold prevS; split <;> omega
  unfold nbS
  generalize prevS (285+k) = p at hp ⊢
  split
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
      ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
      ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

/-- **The star of every source is closed** (every `N`, every source). -/
theorem cyc_src (N : Nat) (rest : Nat → Nat → Nat) (k : Nat) (hk : k < N) :
    Cyclic (lfP N rest) (285+k) (nbS N (285+k)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := star_faces N rest k hk
  intro q hq
  unfold nbS at hq
  split at hq
  · have h7' := h7 (by omega)
    simp only [rot1, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · show lfP N rest 0 (285+k) = lfP N rest (285+k) (prevS (285+k)); rw [h1, h5]
    · show lfP N rest (285+k+1) (285+k) = lfP N rest (285+k) 0; rw [h7'.2, h3]; split <;> omega
    · show lfP N rest 1 (285+k) = lfP N rest (285+k) (285+k+1); rw [h4, h7'.1]; split <;> omega
    · show lfP N rest (prevS (285+k)) (285+k) = lfP N rest (285+k) 1; rw [h6, h2]
  · simp only [rot1, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show lfP N rest 0 (285+k) = lfP N rest (285+k) (prevS (285+k)); rw [h1, h5]
    · show lfP N rest 1 (285+k) = lfP N rest (285+k) 0; rw [h4, h3]; split <;> omega
    · show lfP N rest (prevS (285+k)) (285+k) = lfP N rest (285+k) 1; rw [h6, h2]

/-- Consecutive sources are mutual neighbours. -/
theorem sym_src (N k : Nat) (hk : k + 1 < N) :
    285+k+1 ∈ nbS N (285+k) ∧ 285+k ∈ nbS N (285+k+1) := by
  constructor
  · unfold nbS; split
    · simp
    · omega
  · have h : ¬ (285+k+1 = 285) := by omega
    unfold nbS prevS
    simp only [h, ↓reduceIte]
    split <;> simp

theorem root_mem_nbS (N k : Nat) : 0 ∈ nbS N (285+k) ∧ 1 ∈ nbS N (285+k) := by
  unfold nbS; split <;> simp

theorem not_src_root (k r : Nat) (hr : r = 0 ∨ r = 1) : r ≠ 285+k ∧ r ≠ 285+k+1 := by omega

end ConvexUnfolding.SectionI.Fib.DS
