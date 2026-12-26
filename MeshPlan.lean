import MeshRead
import FlatScan
import Blooming.SweepRead

namespace Mesh
open Bloom Bloom.Search Bloom.Search.Binary Bloom.Search.Binary.Turn
open NetSpace (picks one_pick)

variable {n e : Nat}
abbrev Depth (n : Nat) := Fin (n+1) → Nat

def Data.up (a : Data n e) (d : Depth n) (i : Fin e) :=
  decide (d (a.left i) < d (a.right i))

def Data.child (a : Data n e) (d : Depth n) (i : Fin e) :=
  if a.up d i then a.right i else a.left i

def Data.parent (a : Data n e) (d : Depth n) (i : Fin e) :=
  if a.up d i then a.left i else a.right i

def Data.incoming (a : Data n e) (cut : Fin e → Bool) (d : Depth n)
    (j : Fin n) (i : Fin e) :=
  !(cut i) && decide (a.child d i = j.succ)

def Data.bad (a : Data n e) (cut : Fin e → Bool) (d : Depth n) (i : Fin e) :=
  !(cut i) && decide (d (a.left i) = d (a.right i))

def Data.miss (a : Data n e) (cut : Fin e → Bool) (d : Depth n) (j : Fin n) :=
  !decide (picks (a.incoming cut d j) = 1)

def Good (a : Data n e) (cut : Fin e → Bool) (d : Depth n) :=
  d 0 = 0 ∧ picks (a.bad cut d) = 0 ∧ picks (a.miss cut d) = 0

def Data.payload (a : Data n e) (d : Depth n) (i : Fin e) :=
  hingeWord (n:=n) (a.parent d i,a.pin i)

def Data.output (a : Data n e) (cut : Fin e → Bool) (d : Depth n) :=
  a.header ++ (List.finRange n).flatMap fun j =>
    (List.finRange e).flatMap fun i =>
      if a.incoming cut d j i then a.payload d i else []

variable {a : Data n e} {cut : Fin e → Bool} {d : Depth n}

theorem no_pick {k : Nat} {p : Fin k → Bool} :
    picks p = 0 ↔ ∀ i, p i ≠ true := by
  simp [picks,List.eq_nil_iff_forall_not_mem]

theorem good_iff : Good a cut d ↔
    d 0 = 0 ∧
    (∀ i, cut i = false → d (a.left i) ≠ d (a.right i)) ∧
    ∀ j : Fin n, ∃ b, ∀ i, (cut i = false ∧ a.child d i = j.succ) ↔ i = b := by
  simp only [Good,no_pick,Data.bad,Data.miss,one_pick,Data.incoming,Ne,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,not_and]
  simp

theorem ascend {i : Fin e} (r : d (a.left i) ≠ d (a.right i)) :
    d (a.parent d i) < d (a.child d i) := by
  simp only [Data.child,Data.parent,Data.up,decide_eq_true_eq]
  split <;> omega

theorem climb_settles (u : Fin n → Fin (n+1)) (h : ∀ j, d (u j) < d j.succ)
    (k l : Nat) (f : Fin (n+1)) (hk : d f ≤ k) (hl : d f ≤ l) :
    climb u k f = climb u l f := by
  induction k generalizing l f with
  | zero =>
    cases f using Fin.cases with
    | zero => cases l <;> rfl
    | succ i => have := h i; omega
  | succ k ih =>
    cases f using Fin.cases with
    | zero => cases l <;> rfl
    | succ i =>
      have hd := h i
      cases l with
      | zero => omega
      | succ l =>
        simp only [climb,Fin.cases_succ,ih l (u i) (by omega) (by omega)]

theorem make_tree (u : Fin n → Fin (n+1)) (h : ∀ j, d (u j) < d j.succ)
    (lim : ∀ f, d f ≤ n) : ∃ t : Tree n, t.parent = u := by
  have step (j : Fin n) : climb u (n+1) j.succ = climb u (n+1) (u j) ++ [j] := by
    change climb u n (u j) ++ [j] = _
    rw [climb_settles u h n (n+1) (u j) (lim _) (Nat.le_succ_of_le (lim _))]
  exact ⟨⟨u,climb u (n+1),rfl,step⟩,rfl⟩

theorem rooted (good : Good a cut d) (lim : ∀ f, d f ≤ n) :
    ∃ p : Packet n, ∃ edge : Fin n → Fin e, Assignment a cut p edge ∧
      (∀ j i, a.incoming cut d j i = true ↔ i = edge j) ∧
      (∀ j, p.tree.parent j = a.parent d (edge j)) := by
  obtain ⟨root,ok,unique⟩ := good_iff.mp good
  choose edge chk using unique
  have ends (j) := (chk j (edge j)).mpr rfl
  let u := fun j => a.parent d (edge j)
  have rise (j) : d (u j) < d j.succ := by
    rw [← (ends j).2]
    exact ascend (ok _ (ends j).1)
  obtain ⟨tree,te⟩ := make_tree u rise lim
  let raw : Raw n := ⟨a.planes,fun j => (u j,a.pin (edge j))⟩
  let p : Packet n := ⟨raw.data,tree⟩
  refine ⟨p,edge,⟨rfl,?_,?_,?_,?_⟩,?_,fun j => congrFun te j⟩
  · intro i
    constructor
    · intro c
      have s := ascend (ok i c)
      have nonroot : a.child d i ≠ 0 := by
        intro e
        rw [e,root] at s
        omega
      obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero nonroot
      exact ⟨j,((chk j i).mp ⟨c,hj.symm⟩).symm⟩
    · rintro ⟨j,rfl⟩
      exact (ends j).1
  · intro j k eq
    apply Fin.succ_injective
    rw [← (ends j).2,eq,(ends k).2]
  · intro j
    rw [show p.tree.parent j = a.parent d (edge j) from congrFun te j,← (ends j).2]
    simp only [Data.joins,Data.parent,Data.child]
    split <;> simp
  · intro j; rfl
  · intro j i
    simp only [Data.incoming,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    exact chk j i

end Mesh
