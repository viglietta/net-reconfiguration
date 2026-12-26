import Bridge.DetourUpper
import Bridge.DetourSize
import Bridge.MetricPadding

namespace Bridge.Detour
open SingleCut SingleCut.Marked Leaf
open Metric.Adjust (pad pad_length padded_distance)
open Emit.Fixed (word)
variable {n : Nat}

def empty (n : Nat) : State n := fun _ => false
def last (hn : 0 < n) : Fin n := ⟨n-1,by omega⟩

def setup (hn : 0 < n) : Instance (n+n) where
  nodes := nodes n
  start := empty n
  marked := A (last hn)
  legal := by rw [sem]; exact ok (fun _ => rfl)

theorem first_hit (hn : 0 < n) (bound : Nat) :
    (∃ y k, Path (Flip (Marked.valid (nodes n))) (empty n) y k ∧
      y (A (last hn)) ≠ false ∧ k ≤ bound) ↔ 2^n ≤ bound := by
  rw [sem]
  have e : (last hn).val+1 = n := by simp [last]; omega
  constructor
  · rintro ⟨y,k,p,hit,le⟩
    have endLegal : Legal y := by
      have aux {x y : State n} {s : Nat} (h : Path (R n) x y s) (h0 : Legal x) : Legal y := by
        induction h with
        | refl => exact h0
        | step a _ ih => exact ih a.2.1
      exact aux p (ok (fun _ => rfl))
    have b : y (A (last hn)) = true := by cases h : y (A (last hn)) <;> simp_all
    have low := marked (last hn) p (fun _ _ => ⟨rfl,rfl⟩) b ((endLegal _).1 b)
    rw [e] at low; exact Nat.le_trans low le
  · intro le
    obtain ⟨y,path,h⟩ := top (x := empty n) (last hn) (fun _ => rfl) (fun _ _ => ⟨rfl,rfl⟩)
    rw [e] at path
    exact ⟨y,_,path,by simp [h],le⟩

def puzzle (hn : 0 < n) : NCLWord.Input := ⟨_,setup hn⟩
def family (hn : 0 < n) : NCLWord.Input := pad (puzzle hn) (12*n+3)

theorem base_size (n : Nat) : (nodes n).length ≤ n*(1+2*n) := by
  have bound {α β : Type} (l : List α) (f : α → List β) (u : Nat) (ok : ∀ i, (f i).length ≤ u) :
      (l.flatMap f).length ≤ l.length*u := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have := ok i
      omega
  have row (i : Fin n) : (line i).length ≤ 1+2*n := by
    have h := bound (List.finRange n) (block i) 2 (by intro j; unfold block; split <;> simp)
    rw [List.length_finRange] at h
    change ((List.finRange n).flatMap (block i)).length + 1 ≤ _
    omega
  simpa only [List.length_finRange,nodes] using bound (List.finRange n) line _ row

theorem family_size (hn : 0 < n) :
    (family hn).1 = 2*n ∧ (family hn).2.nodes.length ≤ n * (26*n+7) := by
  have h : (family hn).2.nodes.length ≤ (nodes n).length + (n+n)*(12*n+3) :=
    pad_length (puzzle hn) (12*n+3)
  constructor
  · change n+n=2*n; omega
  · have le := Nat.le_trans h (Nat.add_le_add_right (base_size n) _)
    rw [Nat.add_mul,← Nat.mul_add,← Nat.mul_add] at le
    exact Nat.le_trans le (Nat.mul_le_mul_left _ (by omega))

theorem printed (hn : 0 < n) :
    Metric.Adjust.Printed (Integral.Adjust.compile (word (family hn))) (fun b =>
      (24*n+18)*2^n + 28 ≤ b) := by
  obtain ⟨m,w,D,a,z,code,grid,left,right,e⟩ :=
    padded_distance (puzzle hn) (r := 12*n+3) (fun k => price_bound k)
  refine ⟨m,w,D,a,z,code,grid,left,right,e.reprice ?_⟩
  intro b
  change (∃ y k, Path (Flip (Marked.valid (nodes n))) (empty n) y k ∧
    y (A (last hn)) ≠ false ∧ (12+2*(12*n+3))*k+28 ≤ b) ↔ _
  rw [show 12+2*(12*n+3) = 24*n+18 by omega]
  constructor
  · rintro ⟨y,k,p,h,le⟩
    have lo := (first_hit hn k).mp ⟨y,k,p,h,Nat.le_refl _⟩
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ lo) 28) le
  · intro le
    obtain ⟨y,k,p,h,hi⟩ := (first_hit hn (2^n)).mpr (Nat.le_refl _)
    exact ⟨y,k,p,h,Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) 28) le⟩

end Bridge.Detour
