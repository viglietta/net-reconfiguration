import MeshPlan

namespace Mesh
open Bloom Bloom.Search Bloom.Search.Binary Bloom.Search.Binary.Gen
open NetSpace (picks picks_fast)

variable {n : Nat}
abbrev Grid (n : Nat) := Fin ((n+1)*n) → Bool

theorem position_lt {i j : Nat} (h : i < j) (k : Fin n) :
    i*n + k.val < j*n := by
  have := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at this
  omega

def position (f : Fin (n+1)) (j : Fin n) : Fin ((n+1)*n) :=
  ⟨f.val*n+j.val,position_lt f.isLt j⟩

theorem pos_inj {f g : Fin (n+1)} {i j : Fin n}
    (h : position f i = position g j) : f = g ∧ i = j := by
  have t : f.val*n + i.val = g.val*n + j.val := congrArg Fin.val h
  have same : f = g := by
    apply Fin.ext
    rcases lt_trichotomy f.val g.val with lt|eq|gt
    · have := position_lt lt i; omega
    · exact eq
    · have := position_lt gt j; omega
  subst g
  exact ⟨rfl,Fin.ext (by omega)⟩

def rank (b : Grid n) : Depth n := fun f => picks (fun i => b (position f i))

theorem rank_le (b : Grid n) (f : Fin (n+1)) : rank b f ≤ n := by
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem prefix_len {k : Nat} (h : k ≤ n) :
    picks (fun i : Fin n => decide (i.val < k)) = k := by
  unfold picks
  induction n generalizing k with
  | zero =>
    simp [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.finRange_succ,List.filter_cons,List.filter_map]
      simp [Function.comp_def,ih (Nat.le_of_succ_le_succ h)]

theorem rank_surjective (d : Depth n) (bound : ∀ f, d f ≤ n) :
    ∃ b : Grid n, rank b = d := by
  classical
  let b (k : Fin ((n+1)*n)) := decide
    (∃ (f : Fin (n+1)) (i : Fin n), position f i = k ∧ i.val < d f)
  have test (f : Fin (n+1)) (i : Fin n) : b (position f i) = decide (i.val < d f) := by
    apply Bool.eq_iff_iff.mpr
    simp only [b,decide_eq_true_eq]
    constructor
    · rintro ⟨g,j,h,t⟩
      obtain ⟨rfl,rfl⟩ := pos_inj h
      exact t
    · exact fun h => ⟨f,i,rfl,h⟩
  refine ⟨b,funext fun f => ?_⟩
  simp only [rank,test]
  exact prefix_len (bound f)

variable {X : Type} {w : X → Word} {k : X → Nat} {b : ∀ x, Grid (k x)}
theorem rank_time (t : Len w k) (m : Mask w b)
    (f : ∀ x, Fin (k x + 1)) (hf : Idx w f) :
    Len w (fun x => rank (b x) (f x)) := by
  apply picks_fast (p:=fun x i => b x (position (f x) i)) t
  apply Mask.test (m.lift k) (j:=fun x : Mark k => position (f x.1) x.2)
  exact Len.add ((Len.mul hf t).lift k) (idx w k)

end Mesh
