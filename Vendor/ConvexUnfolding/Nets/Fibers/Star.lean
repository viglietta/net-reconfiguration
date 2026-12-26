module

public import ConvexUnfolding.Nets.Fibers.Retain
public import ConvexUnfolding.Nets.Fibers.DiskFixed

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Disk data at the roots `X_0, X_1, X_2`, and on the whole domain roots ∪ sources ∪ `[10, 217)`, every `N`

`DF.lfN N` (FIB4b) is the full-mesh face on the left of a directed edge for the source stars and the
stars of the fixed vertices `[10, 217)`, but not for the edges at the roots: `2 → 0` (source face `0`),
`1 → 2` (source face `1`) and the root edges into vertices outside `[10, 217)` fall to the fixed-part
default. `lfR N` corrects exactly these: the two source faces in closed form, and the table `rootTab`
(23 directed edges, ext face index `q` in `extFaces0`, full-mesh index `2N+1+q`; each entry is checked
to be a face containing that directed edge, `tab_ok`). Everything else is `DF.lfN N`
(`lfR_eq`: on every edge at a source or at a vertex of `[10, 217)`).

The root stars (from the reference program, exact, untrusted; checked here):
* `nbR N 0 = [X_1, A_{N−1}, …, A_0, X_2] ++ E0`;
* `nbR N 1 = E1 ++ [A_0, …, A_{N−1}]`;
* `nbR N 2 = [X_0, A_0] ++ E2` (independent of `N`),
with `E0`, `E1`, `E2` fixed lists of labels `< 285`.

Proved, for every `N ≥ 1`:
* `cyc_root` (**the stars of the three roots are closed**): `Cyclic (lfR N) c (nbR N c)`, `c < 3`;
* `nodup_root`;
* `disk_all`: on `Dom N = roots ∪ sources ∪ [10, 217)` with `nbAll N` (roots `nbR`, sources `DS.nbS`,
  fixed vertices `DF.nbF`): duplicate-free neighbour lists, **`Cyclic (lfR N)` at every vertex**, and
  symmetry of the neighbour relation inside `Dom N`.

Kernel checks: the Bool chains `cd`/`chB` on the three fixed runs, `tab_ok` (23 face lookups), and
`fixed_root_ok0..2` (the root neighbours of the 207 fixed rows, three chunks of 69).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.ST

open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (F0)

/-! ## 1. The corrected face map -/

/-- Root edges outside the source patch and outside `[10, 217)`: `((a, b), q)`, `q` the face of
`extFaces0` on the left of `a → b`. -/
def rootTab : List ((Nat × Nat) × Nat) :=
  [((1,0),140), ((0,2),286), ((0,9),137), ((9,0),286), ((0,3),0), ((3,0),139), ((0,4),140), ((4,0),1),
   ((1,4),145), ((4,1),140), ((1,5),141), ((5,1),144), ((1,6),281), ((6,1),143), ((2,1),281),
   ((2,6),283), ((6,2),281), ((2,7),282), ((7,2),285), ((2,8),295), ((8,2),282), ((2,9),286),
   ((9,2),288)]

theorem ifp {α : Sort _} {c : Prop} [Decidable c] (a b : α) (h : c) : (if c then a else b) = a :=
  by simp [h]
theorem ifn {α : Sort _} {c : Prop} [Decidable c] (a b : α) (h : ¬ c) : (if c then a else b) = b :=
  by simp [h]

def tabLook : List ((Nat × Nat) × Nat) → Nat → Nat → Option Nat
  | [], _, _ => none
  | e :: t, a, b => if e.1.1 = a ∧ e.1.2 = b then some e.2 else tabLook t a b

/-- Fixed-part face index (in `extFaces0`) on the left of `a → b`. -/
def lfX (a b : Nat) : Nat :=
  match tabLook rootTab a b with
  | some q => q
  | none => DF.lfE a b

/-- **The full-mesh face on the left of `a → b`**, correct at the roots. -/
def lfR (N a b : Nat) : Nat :=
  if a = 2 ∧ b = 0 then 0
  else if a = 1 ∧ b = 2 then 1
  else if (a < 3 ∨ b < 3) ∧ a < 285 ∧ b < 285 ∧ ¬(a = 0 ∧ b = 1) then 2*N+1 + lfX a b
  else DF.lfN N a b

/-- Every table entry is an upper-or-lower face of `extFaces0` containing its directed edge. -/
theorem tab_ok : rootTab.all (fun e => decide (e.2 < 1797) && DF.dirIn (F0 e.2) e.1.1 e.1.2) = true := by
  decide +kernel

theorem tab_keys : rootTab.all (fun e => decide (e.1.1 < 10 ∨ 217 ≤ e.1.1) && decide (e.1.2 < 10 ∨ 217 ≤ e.1.2))
    = true := by decide

theorem tabLook_none (l : List ((Nat × Nat) × Nat)) (a b : Nat) (h : ∀ e ∈ l, ¬(e.1.1 = a ∧ e.1.2 = b)) :
    tabLook l a b = none := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    unfold tabLook
    rw [ifn _ _ (h e (List.mem_cons_self))]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem lfX_fixed (a b : Nat) (h : (10 ≤ a ∧ a < 217) ∨ (10 ≤ b ∧ b < 217)) : lfX a b = DF.lfE a b := by
  have hn : tabLook rootTab a b = none := by
    apply tabLook_none
    intro e he hab
    have := List.all_eq_true.mp tab_keys e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  unfold lfX; rw [hn]

/-- **`lfR` is `DF.lfN` on every edge at a source or at a vertex of `[10, 217)`.** -/
theorem lfR_eq (N a b : Nat) (h : 285 ≤ a ∨ 285 ≤ b ∨ (10 ≤ a ∧ a < 217) ∨ (10 ≤ b ∧ b < 217)) :
    lfR N a b = DF.lfN N a b := by
  unfold lfR
  rw [ifn _ _ (by omega), ifn _ _ (by omega)]
  by_cases hc : (a < 3 ∨ b < 3) ∧ a < 285 ∧ b < 285 ∧ ¬(a = 0 ∧ b = 1)
  · rw [ifp _ _ hc, lfX_fixed a b (by omega)]
    unfold DF.lfN
    rw [DF.lfP_fixed N _ a b hc.2.1 hc.2.2.1 (by omega)]
  · rw [ifn _ _ hc]

/-! ## 2. Codes of root edges (independent of `N`) -/

/-- `N`-independent code of a root edge: `0`, `1` the source faces `0`, `1`; `2` the port face `2N`;
`q + 3` the face `2N+1+q`. -/
def cd (a b : Nat) : Nat :=
  if a = 2 ∧ b = 0 then 0 else if a = 1 ∧ b = 2 then 1 else if a = 0 ∧ b = 1 then 2 else lfX a b + 3

def enc (N c : Nat) : Nat := if c = 0 then 0 else if c = 1 then 1 else if c = 2 then 2*N else 2*N+1 + (c-3)

theorem enc_inj (N c c' : Nat) (hN : 1 ≤ N) (h : enc N c = enc N c') : c = c' := by
  unfold enc at h
  repeat' split at h
  all_goals omega

theorem lfR_enc (N a b : Nat) (ha : a < 285) (hb : b < 285) (hr : a < 3 ∨ b < 3) : lfR N a b = enc N (cd a b) := by
  unfold lfR cd enc
  by_cases h1 : a = 2 ∧ b = 0
  · simp only [h1, and_self, ite_true]
  · rw [ifn _ _ h1, ifn _ _ h1]
    by_cases h2 : a = 1 ∧ b = 2
    · simp only [h2, and_self, ite_true]; decide
    · rw [ifn _ _ h2, ifn _ _ h2]
      by_cases h3 : a = 0 ∧ b = 1
      · rw [ifn _ _ (by omega), ifp _ _ h3]
        obtain ⟨rfl, rfl⟩ := h3
        unfold DF.lfN DS.lfP; simp
      · rw [ifp _ _ ⟨hr, ha, hb, h3⟩, ifn _ _ h3]
        simp only [show ¬ (lfX a b + 3 = 0) by omega, show ¬ (lfX a b + 3 = 1) by omega,
          show ¬ (lfX a b + 3 = 2) by omega, ite_false]
        omega

/-! ## 3. Chains and closed stars -/

/-- Consecutive pairs of a list satisfy `R`. -/
def Ch (R : Nat → Nat → Prop) : List Nat → Prop
  | x :: y :: t => R x y ∧ Ch R (y :: t)
  | _ => True

def lastOr : List Nat → Nat → Nat
  | [], d => d
  | x :: t, _ => lastOr t x

theorem lastOr_append (l1 l2 : List Nat) (d : Nat) : lastOr (l1 ++ l2) d = lastOr l2 (lastOr l1 d) := by
  induction l1 generalizing d with
  | nil => rfl
  | cons x t ih => exact ih x

theorem ch_append (R : Nat → Nat → Prop) (l1 : List Nat) (y : Nat) (l2 : List Nat) (h1 : Ch R l1)
    (hj : l1 ≠ [] → R (lastOr l1 0) y) (h2 : Ch R (y :: l2)) : Ch R (l1 ++ y :: l2) := by
  induction l1 with
  | nil => exact h2
  | cons x t ih =>
    cases t with
    | nil => exact ⟨hj (by simp), h2⟩
    | cons x' t' =>
      refine ⟨h1.1, ih h1.2 (fun _ => hj (by simp)) ⟩

/-- **A chain around `z` that closes up is a closed star.** -/
theorem cyc_of_ch (lf : Nat → Nat → Nat) (z a : Nat) (t : List Nat)
    (hch : Ch (fun x y => lf y z = lf z x) (a :: t)) (hw : lf a z = lf z (lastOr t a)) :
    Cyclic lf z (a :: t) := by
  have aux : ∀ (t : List Nat) (x : Nat), Ch (fun x y => lf y z = lf z x) (x :: t) →
      lf a z = lf z (lastOr t x) → ∀ q ∈ List.zip (x :: t) (t ++ [a]), lf q.2 z = lf z q.1 := by
    intro t
    induction t with
    | nil =>
      intro x _ hw q hq
      simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      subst hq; exact hw
    | cons y t' ih =>
      intro x hch hw q hq
      simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hch.1
      · exact ih y hch.2 hw q hq
  intro q hq
  exact aux t a hch hw q hq

/-- Codes of consecutive pairs agree (`R x y` for the root `c`). -/
def chB (c : Nat) : List Nat → Bool
  | x :: y :: t => (cd y c == cd c x) && chB c (y :: t)
  | _ => true

theorem ch_of_chB (N c : Nat) (hN : 1 ≤ N) (hc : c < 3) :
    ∀ (l : List Nat), (∀ x ∈ l, x < 285) → chB c l = true → Ch (fun x y => lfR N y c = lfR N c x) l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | x :: y :: t, hl, hb => by
    simp only [chB, Bool.and_eq_true, beq_iff_eq] at hb
    refine ⟨?_, ch_of_chB N c hN hc (y :: t) (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hb.2⟩
    show lfR N y c = lfR N c x
    rw [lfR_enc N y c (hl y (by simp)) (by omega) (Or.inr hc), lfR_enc N c x (by omega) (hl x (by simp)) (Or.inl hc),
      hb.1]

theorem ch_congr (R R' : Nat → Nat → Prop) : ∀ (l : List Nat), (∀ x y, R x y → R' x y) → Ch R l → Ch R' l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | x :: y :: t, h, hc => ⟨h x y hc.1, ch_congr R R' (y :: t) h hc.2⟩

/-! ## 4. The root stars -/

/-- `[A_{n−1}, …, A_0]`. -/
def srcDown : Nat → List Nat
  | 0 => []
  | n+1 => (285+n) :: srcDown n

/-- `[A_k, …, A_{k+n−1}]`. -/
def srcUp : Nat → Nat → List Nat
  | _, 0 => []
  | k, n+1 => (285+k) :: srcUp (k+1) n

def E0 : List Nat := [9, 78, 3, 15, 16, 36, 37, 14, 11, 10, 4]
def E1 : List Nat := [0, 4, 80, 81, 84, 107, 106, 86, 85, 5, 79, 6, 2]
def E2 : List Nat := [1, 6, 148, 7, 8, 158, 159, 190, 191, 157, 166, 167, 205, 206, 165, 160, 161, 162,
  196, 197, 149, 9]

/-- Counterclockwise neighbours of the roots. -/
def nbR (N c : Nat) : List Nat :=
  if c = 0 then 1 :: srcDown N ++ 2 :: E0
  else if c = 1 then E1 ++ srcUp 0 N
  else 0 :: 285 :: E2

theorem fixed_lists : (2 :: E0).all (fun x => decide (x < 285)) = true ∧ E1.all (fun x => decide (x < 285)) = true ∧
    E2.all (fun x => decide (x < 285)) = true ∧ chB 0 (2 :: E0) = true ∧ chB 1 E1 = true ∧ chB 2 E2 = true ∧
    cd 1 0 = cd 0 4 ∧ cd 0 2 = cd 2 9 ∧ lastOr E0 2 = 4 ∧ lastOr E2 285 = 9 ∧ lastOr E1 0 = 2 := by
  decide +kernel

theorem lt285 (l : List Nat) (h : l.all (fun x => decide (x < 285)) = true) : ∀ x ∈ l, x < 285 := by
  intro x hx; have := List.all_eq_true.mp h x hx; simpa using this

theorem mem_srcDown (n x : Nat) : x ∈ srcDown n ↔ 285 ≤ x ∧ x < 285 + n := by
  induction n with
  | zero => simp [srcDown]
  | succ n ih => simp only [srcDown, List.mem_cons, ih]; omega

theorem mem_srcUp (n k x : Nat) : x ∈ srcUp k n ↔ 285 + k ≤ x ∧ x < 285 + k + n := by
  induction n generalizing k with
  | zero => simp [srcUp]
  | succ n ih => simp only [srcUp, List.mem_cons, ih]; omega

theorem srcDown_nodup (n : Nat) : (srcDown n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih => exact List.nodup_cons.mpr ⟨fun h => by rw [mem_srcDown] at h; omega, ih⟩

theorem srcUp_nodup (n k : Nat) : (srcUp k n).Nodup := by
  induction n generalizing k with
  | zero => exact List.nodup_nil
  | succ n ih => exact List.nodup_cons.mpr ⟨fun h => by rw [mem_srcUp] at h; omega, ih (k+1)⟩

theorem lastOr_srcDown (n d : Nat) (h : 0 < n) : lastOr (srcDown n) d = 285 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => show lastOr (srcDown (n+1)) (285+(n+1)) = 285; exact ih _ (by omega)

theorem lastOr_srcUp (n k d : Nat) (h : 0 < n) : lastOr (srcUp k n) d = 285 + k + n - 1 := by
  induction n generalizing k d with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [srcUp, lastOr]
    | succ n => rw [show srcUp k (n+1+1) = (285+k) :: srcUp (k+1) (n+1) from rfl, lastOr, ih (k+1) _ (by omega)]; omega

theorem srcDown_succ (n : Nat) : srcDown (n+1) = (285+n) :: srcDown n := rfl

/-- The descending source run at `X_0`. -/
theorem ch_srcDown (N : Nat) : ∀ n, n ≤ N → Ch (fun x y => lfR N y 0 = lfR N 0 x) (srcDown n)
  | 0, _ => trivial
  | 1, _ => trivial
  | n+2, hn => by
    rw [srcDown_succ, srcDown_succ]
    refine ⟨?_, by rw [← srcDown_succ]; exact ch_srcDown N (n+1) (by omega)⟩
    show lfR N (285+n) 0 = lfR N 0 (285+(n+1))
    rw [lfR_eq N _ _ (by omega), lfR_eq N _ _ (by omega)]
    unfold DF.lfN
    rw [DS.sf3 N _ n (by omega), DS.sf1 N _ (n+1) (by omega), ifp _ _ (by omega)]

/-- The ascending source run at `X_1`. -/
theorem ch_srcUp (N : Nat) : ∀ n k, k + n ≤ N → Ch (fun x y => lfR N y 1 = lfR N 1 x) (srcUp k n)
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | n+2, k, hn => by
    show (lfR N (285+(k+1)) 1 = lfR N 1 (285+k)) ∧ Ch _ (srcUp (k+1) (n+1))
    refine ⟨?_, ch_srcUp N (n+1) (k+1) (by omega)⟩
    rw [lfR_eq N _ _ (by omega), lfR_eq N _ _ (by omega)]
    unfold DF.lfN
    rw [DS.sf2 N _ (k+1) (by omega), DS.sf4 N _ k (by omega), ifp _ _ (by omega)]

theorem lfR_src (N a b : Nat) (h : 285 ≤ a ∨ 285 ≤ b) : lfR N a b = DS.lfP N (fun a b => 2*N+1 + DF.lfE a b) a b :=
  lfR_eq N a b (by omega)

theorem lfR_2_0 (N : Nat) : lfR N 2 0 = 0 := by unfold lfR; simp
theorem lfR_1_2 (N : Nat) : lfR N 1 2 = 1 := by unfold lfR; simp
theorem lfR_0_1 (N : Nat) : lfR N 0 1 = 2*N := by unfold lfR DF.lfN DS.lfP; simp
theorem lfR_0_A0 (N : Nat) (hN : 1 ≤ N) : lfR N 0 285 = 0 :=
  (lfR_src N 0 285 (by omega)).trans (DS.sf1 N _ 0 (by omega))
theorem lfR_A0_1 (N : Nat) (hN : 1 ≤ N) : lfR N 285 1 = 1 :=
  (lfR_src N 285 1 (by omega)).trans (DS.sf2 N _ 0 (by omega))
theorem lfR_A0_2 (N : Nat) (hN : 1 ≤ N) : lfR N 285 2 = 0 := by
  rw [lfR_src N 285 2 (by omega)]; unfold DS.lfP; rw [ifp _ _ (by omega)]; unfold DS.lfFrom; simp
theorem lfR_2_A0 (N : Nat) (hN : 1 ≤ N) : lfR N 2 285 = 1 := by
  rw [lfR_src N 2 285 (by omega)]; unfold DS.lfP; rw [ifn _ _ (by omega), ifp _ _ (by omega)]; unfold DS.lfTo; simp
theorem lfR_last_0 (N : Nat) (hN : 1 ≤ N) : lfR N (285+(N-1)) 0 = 2*N := by
  rw [lfR_src _ _ _ (by omega), DS.sf3 N _ (N-1) (by omega), ifn _ _ (by omega)]
theorem lfR_1_last (N : Nat) (hN : 1 ≤ N) : lfR N 1 (285+(N-1)) = 2*N := by
  rw [lfR_src _ _ _ (by omega), DS.sf4 N _ (N-1) (by omega), ifn _ _ (by omega)]
theorem lastOr_srcUp1 (N : Nat) (hN : 1 ≤ N) : lastOr (srcUp 1 (N-1)) 285 = 285 + (N-1) := by
  by_cases h : N = 1
  · subst h; rfl
  · rw [lastOr_srcUp (N-1) 1 285 (by omega)]; omega

/-- **The stars of the three roots are closed, every `N ≥ 1`.** -/
theorem cyc_root (N c : Nat) (hN : 1 ≤ N) (hc : c < 3) : Cyclic (lfR N) c (nbR N c) := by
  obtain ⟨l0, l1, l2, b0, b1, b2, w0, w2, la0, la2, la1⟩ := fixed_lists
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · -- `X_0`
    have e : nbR N 0 = 1 :: (srcDown N ++ 2 :: E0) := by unfold nbR; simp
    rw [e]
    apply cyc_of_ch
    · rw [← List.cons_append]
      apply ch_append
      · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
        rw [srcDown_succ]
        refine ⟨?_, by rw [← srcDown_succ]; exact ch_srcDown (n+1) (n+1) (Nat.le_refl _)⟩
        show lfR (n+1) (285+n) 0 = lfR (n+1) 0 1
        have := lfR_last_0 (n+1) (by omega)
        rw [show n + 1 - 1 = n by omega] at this
        rw [this, lfR_0_1]
      · intro _
        show lfR N 2 0 = lfR N 0 (lastOr (1 :: srcDown N) 0)
        rw [show lastOr (1 :: srcDown N) 0 = lastOr (srcDown N) 1 from rfl, lastOr_srcDown N 1 (by omega),
          lfR_2_0, lfR_0_A0 N hN]
      · exact ch_of_chB N 0 hN (by omega) _ (lt285 _ l0) b0
    · show lfR N 1 0 = lfR N 0 (lastOr (srcDown N ++ 2 :: E0) 1)
      rw [lastOr_append, show lastOr (2 :: E0) (lastOr (srcDown N) 1) = lastOr E0 2 from rfl, la0,
        lfR_enc N 1 0 (by omega) (by omega) (by omega), lfR_enc N 0 4 (by omega) (by omega) (by omega), w0]
  · -- `X_1`
    have e : nbR N 1 = 0 :: (E1.tail ++ 285 :: srcUp 1 (N-1)) := by
      unfold nbR
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      simp [E1, srcUp]
    rw [e]
    apply cyc_of_ch
    · rw [← List.cons_append, show 0 :: E1.tail = E1 from rfl]
      apply ch_append
      · exact ch_of_chB N 1 hN (by omega) _ (lt285 _ l1) b1
      · intro _
        rw [la1]
        show lfR N 285 1 = lfR N 1 2
        rw [lfR_A0_1 N hN, lfR_1_2]
      · have h := ch_srcUp N N 0 (by omega)
        obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
        exact h
    · show lfR N 0 1 = lfR N 1 (lastOr (E1.tail ++ 285 :: srcUp 1 (N-1)) 0)
      rw [lastOr_append, show lastOr (285 :: srcUp 1 (N-1)) (lastOr E1.tail 0) = lastOr (srcUp 1 (N-1)) 285 from rfl,
        lastOr_srcUp1 N hN, lfR_0_1, lfR_1_last N hN]
  · -- `X_2`
    have e : nbR N 2 = 0 :: 285 :: E2 := by unfold nbR; simp
    rw [e]
    apply cyc_of_ch
    · refine ⟨?_, ?_, ?_⟩
      · show lfR N 285 2 = lfR N 2 0
        rw [lfR_A0_2 N hN, lfR_2_0]
      · show lfR N 1 2 = lfR N 2 285
        rw [lfR_1_2, lfR_2_A0 N hN]
      · exact ch_of_chB N 2 hN (by omega) _ (lt285 _ l2) b2
    · show lfR N 0 2 = lfR N 2 (lastOr (285 :: E2) 0)
      rw [show lastOr (285 :: E2) 0 = lastOr E2 285 from rfl, la2,
        lfR_enc N 0 2 (by omega) (by omega) (by omega), lfR_enc N 2 9 (by omega) (by omega) (by omega), w2]

theorem fixed_lists2 : (2 :: E0).Nodup ∧ E1.Nodup ∧ (0 :: 285 :: E2).Nodup ∧ 1 ∉ 2 :: E0 ∧ 0 ∉ 2 :: E0 ∧
    1 ∉ E1 ∧ 2 ∉ 0 :: 285 :: E2 ∧ 0 ∈ E1 ∧ 2 ∈ E1 ∧ 2 ∈ 2 :: E0 := by decide

theorem nodup_root (N c : Nat) (hc : c < 3) : (nbR N c).Nodup := by
  obtain ⟨n0, n1, n2, m10, _, _, _, _, _, _⟩ := fixed_lists2
  obtain ⟨l0, l1, l2, _⟩ := fixed_lists
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · have e : nbR N 0 = 1 :: (srcDown N ++ 2 :: E0) := by unfold nbR; simp
    rw [e]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨srcDown_nodup N, n0, ?_⟩⟩
    · rcases List.mem_append.mp h with h | h
      · rw [mem_srcDown] at h; omega
      · exact m10 h
    · intro a ha b hb hab
      rw [mem_srcDown] at ha
      have := lt285 _ l0 b hb
      omega
  · have e : nbR N 1 = E1 ++ srcUp 0 N := by unfold nbR; simp
    rw [e]
    refine List.nodup_append.mpr ⟨n1, srcUp_nodup N 0, ?_⟩
    intro a ha b hb hab
    rw [mem_srcUp] at hb
    have := lt285 _ l1 a ha
    omega
  · have e : nbR N 2 = 0 :: 285 :: E2 := by unfold nbR; simp
    rw [e]; exact n2

/-! ## 5. The whole domain: roots, sources, fixed vertices -/

/-- The vertices with disk data: roots, sources, and `[10, 217)` (helpers and `C_c`). -/
def Dom (N z : Nat) : Prop := z < 3 ∨ (285 ≤ z ∧ z < 285 + N) ∨ (10 ≤ z ∧ z < 217)

/-- Counterclockwise neighbours on the domain. -/
def nbAll (N z : Nat) : List Nat := if z < 3 then nbR N z else if 285 ≤ z then DS.nbS N z else DF.nbF z

theorem cyclic_congr (lf lf' : Nat → Nat → Nat) (z : Nat) (l : List Nat)
    (h : ∀ a b, (a = z ∨ b = z) → lf a b = lf' a b) (hc : Cyclic lf z l) : Cyclic lf' z l := by
  intro q hq
  rw [← h _ _ (Or.inr rfl), ← h _ _ (Or.inl rfl)]
  exact hc q hq

/-- **Disk data on the domain**: duplicate-free neighbour lists and closed stars, every `N ≥ 1`. -/
theorem disk_cyc (N z : Nat) (hN : 1 ≤ N) (hz : Dom N z) :
    (nbAll N z).Nodup ∧ Cyclic (lfR N) z (nbAll N z) := by
  unfold Dom at hz
  unfold nbAll
  by_cases h3 : z < 3
  · rw [ifp _ _ h3]; exact ⟨nodup_root N z h3, cyc_root N z hN h3⟩
  · rw [ifn _ _ h3]
    by_cases hs : 285 ≤ z
    · rw [ifp _ _ hs]
      obtain ⟨k, rfl⟩ : ∃ k, z = 285 + k := ⟨z - 285, by omega⟩
      refine ⟨DS.nbS_nodup N k, ?_⟩
      apply cyclic_congr (DF.lfN N) (lfR N)
      · intro a b hab; exact (lfR_eq N a b (by omega)).symm
      · exact DF.cyc_src_N N k (by omega)
    · rw [ifn _ _ hs]
      obtain ⟨hnd, _⟩ := DF.fixed_disk z (by omega) (by omega)
      refine ⟨hnd, ?_⟩
      apply cyclic_congr (DF.lfN N) (lfR N)
      · intro a b hab; exact (lfR_eq N a b (by omega)).symm
      · exact DF.cyc_fixed_N N z (by omega) (by omega)

/-- The fixed part of the root rows. -/
def fixedPart (c : Nat) : List Nat := if c = 0 then E0 else if c = 1 then E1 else E2

def fixedRootB (lo n : Nat) : Bool :=
  (List.range n).all (fun i => (DF.nbF (lo + i)).all (fun w => !(decide (w < 3)) || (fixedPart w).contains (lo + i)))

theorem fixed_root_ok0 : fixedRootB 10 69 = true := by decide +kernel
theorem fixed_root_ok1 : fixedRootB 79 69 = true := by decide +kernel
theorem fixed_root_ok2 : fixedRootB 148 69 = true := by decide +kernel

theorem root_fixed_ok : (List.range 3).all (fun c => (fixedPart c).all (fun w =>
    !(decide (10 ≤ w ∧ w < 217)) || (DF.nbF w).contains c)) = true := by decide +kernel

theorem fixedPart_sub (N c w : Nat) (hc : c < 3) (hw : w ∈ fixedPart c) : w ∈ nbR N c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · unfold nbR; simp only [ite_true]; unfold fixedPart at hw; simp only [ite_true] at hw
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hw)))
  · unfold nbR; simp only [show ¬ ((1:Nat) = 0) by decide, ite_false, ite_true]
    unfold fixedPart at hw; simp only [show ¬ ((1:Nat) = 0) by decide, ite_false, ite_true] at hw
    exact List.mem_append.mpr (Or.inl hw)
  · unfold nbR; simp only [show ¬ ((2:Nat) = 0) by decide, show ¬ ((2:Nat) = 1) by decide, ite_false]
    unfold fixedPart at hw; simp only [show ¬ ((2:Nat) = 0) by decide, show ¬ ((2:Nat) = 1) by decide, ite_false] at hw
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)

theorem fixed_to_root (N z w : Nat) (h1 : 10 ≤ z) (h2 : z < 217) (hw : w ∈ DF.nbF z) (hw3 : w < 3) :
    z ∈ nbR N w := by
  apply fixedPart_sub N w z hw3
  have hc : fixedRootB (if z < 79 then 10 else if z < 148 then 79 else 148) 69 = true := by
    split
    · exact fixed_root_ok0
    · split
      · exact fixed_root_ok1
      · exact fixed_root_ok2
  unfold fixedRootB at hc
  generalize hlo : (if z < 79 then 10 else if z < 148 then 79 else 148) = lo at hc
  have hlo1 : lo ≤ z ∧ z < lo + 69 := by
    rw [← hlo]; split
    · omega
    · split <;> omega
  have := List.all_eq_true.mp hc (z - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (z - lo) = z by omega] at this
  have := List.all_eq_true.mp this w hw
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_iff_mem] at this
  rcases this with h | h
  · exact absurd hw3 h
  · exact h

theorem fixedPart_ok : (List.range 3).all (fun c => (fixedPart c).all (fun w =>
    decide (w < 285) && (!(decide (w < 3)) || !(w == c)))) = true := by decide

/-- Every element of a root row is a root, a source, or a fixed-part label `< 285`. -/
theorem nbR_cases (N c w : Nat) (hN : 1 ≤ N) (hc : c < 3) (hw : w ∈ nbR N c) :
    (w < 3 ∧ w ≠ c) ∨ (285 ≤ w ∧ w < 285 + N ∧ (c = 2 → w = 285)) ∨ (3 ≤ w ∧ w < 285 ∧ w ∈ fixedPart c) := by
  have hE : ∀ c', c' < 3 → ∀ w ∈ fixedPart c', w < 285 ∧ (w < 3 → w ≠ c' ∧ w ≠ c') := by
    intro c' hc' w hw
    have h1 := List.all_eq_true.mp fixedPart_ok c' (List.mem_range.mpr hc')
    have h2 := List.all_eq_true.mp h1 w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h2
    omega
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · have e : nbR N 0 = 1 :: (srcDown N ++ 2 :: fixedPart 0) := by unfold nbR fixedPart; simp
    rw [e] at hw
    simp only [List.mem_cons, List.mem_append, mem_srcDown] at hw
    rcases hw with rfl | h | rfl | h
    · omega
    · omega
    · omega
    · have := hE 0 (by omega) w h
      by_cases h3 : w < 3
      · exact Or.inl ⟨h3, (this.2 h3).1⟩
      · exact Or.inr (Or.inr ⟨by omega, this.1, h⟩)
  · have e : nbR N 1 = fixedPart 1 ++ srcUp 0 N := by unfold nbR fixedPart; simp
    rw [e] at hw
    simp only [List.mem_append, mem_srcUp] at hw
    rcases hw with h | h
    · have := hE 1 (by omega) w h
      by_cases h3 : w < 3
      · exact Or.inl ⟨h3, (this.2 h3).1⟩
      · exact Or.inr (Or.inr ⟨by omega, this.1, h⟩)
    · omega
  · have e : nbR N 2 = 0 :: 285 :: fixedPart 2 := by unfold nbR fixedPart; simp
    rw [e] at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | h
    · omega
    · exact Or.inr (Or.inl ⟨by omega, by omega, fun _ => rfl⟩)
    · have := hE 2 (by omega) w h
      by_cases h3 : w < 3
      · exact Or.inl ⟨h3, (this.2 h3).1⟩
      · exact Or.inr (Or.inr ⟨by omega, this.1, h⟩)

theorem root_in_root (N c w : Nat) (hc : c < 3) (hw : w < 3) (hne : w ≠ c) : c ∈ nbR N w := by
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> (try omega)
  · unfold nbR; simp
  · unfold nbR; simp
  · exact fixedPart_sub N 1 0 (by omega) (by decide)
  · exact fixedPart_sub N 1 2 (by omega) (by decide)
  · unfold nbR; simp
  · exact fixedPart_sub N 2 1 (by omega) (by decide)

theorem nbS_cases (N z w : Nat) (hw : w ∈ DS.nbS N z) :
    w = DS.prevS z ∨ w = 0 ∨ (w = z + 1 ∧ z + 1 < 285 + N) ∨ w = 1 := by
  unfold DS.nbS at hw
  split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;> omega

/-- **Symmetry of the neighbour relation on the domain.** -/
theorem disk_sym (N z w : Nat) (hN : 1 ≤ N) (hz : Dom N z) (hw : Dom N w) (hzw : w ∈ nbAll N z) :
    z ∈ nbAll N w := by
  unfold Dom at hz hw
  unfold nbAll at hzw ⊢
  by_cases hz3 : z < 3
  · rw [ifp _ _ hz3] at hzw
    rcases nbR_cases N z w hN hz3 hzw with ⟨hw3, hne⟩ | ⟨hs1, hs2, h2⟩ | ⟨h1, h2, hf⟩
    · rw [ifp _ _ hw3]; exact root_in_root N z w hz3 hw3 hne
    · rw [ifn _ _ (by omega), ifp _ _ hs1]
      obtain ⟨k, rfl⟩ : ∃ k, w = 285 + k := ⟨w - 285, by omega⟩
      rcases (show z = 0 ∨ z = 1 ∨ z = 2 by omega) with rfl | rfl | rfl
      · exact (DS.root_mem_nbS N k).1
      · exact (DS.root_mem_nbS N k).2
      · have := h2 rfl
        rw [this]; unfold DS.nbS DS.prevS; split <;> simp
    · rw [ifn _ _ (by omega), ifn _ _ (by omega)]
      have hfw : 10 ≤ w ∧ w < 217 := by omega
      have := List.all_eq_true.mp root_fixed_ok z (List.mem_range.mpr hz3)
      have := List.all_eq_true.mp this w hf
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_iff_mem] at this
      rcases this with h | h
      · exact absurd hfw h
      · exact h
  · rw [ifn _ _ hz3] at hzw
    by_cases hzs : 285 ≤ z
    · rw [ifp _ _ hzs] at hzw
      rcases nbS_cases N z w hzw with rfl | rfl | ⟨rfl, hlt⟩ | rfl
      · unfold DS.prevS at hw ⊢
        by_cases h285 : z = 285
        · subst h285; simp only [ite_true] at hw ⊢
          rw [ifp _ _ (by omega)]; unfold nbR; simp
        · rw [ifn _ _ h285] at hw ⊢
          rw [ifn _ _ (by omega), ifp _ _ (by omega)]
          unfold DS.nbS; rw [ifp _ _ (by omega)]
          simp only [List.mem_cons]; omega
      · rw [ifp _ _ (by omega)]; unfold nbR; simp only [ite_true]
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl ((mem_srcDown N z).mpr (by omega))))
      · rw [ifn _ _ (by omega), ifp _ _ (by omega)]
        unfold DS.nbS DS.prevS
        simp only [show ¬ (z + 1 = 285) by omega, ite_false, show z + 1 - 1 = z by omega]
        split <;> simp
      · rw [ifp _ _ (by omega)]; unfold nbR; simp only [show ¬ ((1:Nat) = 0) by decide, ite_false, ite_true]
        exact List.mem_append.mpr (Or.inr ((mem_srcUp N 0 z).mpr (by omega)))
    · rw [ifn _ _ hzs] at hzw
      obtain ⟨_, _, hlt, hsym, _⟩ := DF.fixed_disk z (by omega) (by omega)
      have hw285 := hlt w hzw
      by_cases hw3 : w < 3
      · rw [ifp _ _ hw3]; exact fixed_to_root N z w (by omega) (by omega) hzw hw3
      · rw [ifn _ _ hw3, ifn _ _ (by omega)]
        exact hsym w hzw (by omega) (by omega)

end ConvexUnfolding.SectionI.Fib.ST
