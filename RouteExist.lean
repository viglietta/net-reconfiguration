import MeshPlan

namespace Mesh
open Bloom Bloom.Search Bloom.Search.Binary Bloom.Search.Binary.Turn

variable {n e : Nat}

private inductive Distance (a : Data n e) : Fin (n+1) → Nat → Prop where
  | root : Distance a 0 0
  | via {f g k} (i : Fin e) (edge : a.joins i f g) (tail : Distance a g k) :
      Distance a f (k+1)

private theorem length_exists (a : Data n e) (f : Fin (n+1))
    (path : Walk (fun f g => ∃ i, a.joins i f g) f 0) : ∃ k, Distance a f k := by
  generalize eq : (0 : Fin (n+1)) = g at path
  induction path with
  | stay => cases eq; exact ⟨0,.root⟩
  | step h _ ih =>
    obtain ⟨k,tail⟩ := ih eq
    obtain ⟨i,u⟩ := h
    exact ⟨k+1,.via i u tail⟩

theorem layout_to_root (a : Data n e)
    (conn : ∀ f : Fin (n+1), Walk (fun f g => ∃ i, a.joins i f g) f 0) :
    ∃ b : Fin e → Bool, ∃ p, Layout a b p := by
  classical
  have ex := fun f => length_exists a f (conn f)
  let d : Depth n := fun f => Nat.find (ex f)
  have pred (j : Fin n) : ∃ g i, a.joins i g j.succ ∧ d g < d j.succ := by
    have nearer (k : Nat) (h : Distance a j.succ k) :
        ∃ g i, a.joins i g j.succ ∧ d g < k := by
      cases h with
      | via i edge tail =>
        exact ⟨_,i,edge.symm,Nat.lt_succ_of_le (Nat.find_min' (ex _) tail)⟩
    exact nearer _ (Nat.find_spec (ex j.succ))
  choose par edge ok using pred
  have lower : ∀ j, d (par j) < d j.succ := fun j => (ok j).2
  let path := fun f => climb par (d f + 1) f
  have step (j : Fin n) : path j.succ = path (par j) ++ [j] := by
    change climb par (d j.succ) (par j) ++ [j] = _
    rw [climb_settles par lower (d j.succ) (d (par j) + 1) (par j) (lower j).le (Nat.le_succ _)]
  let tree : Tree n := ⟨par,path,rfl,step⟩
  let raw : Raw n := ⟨a.planes,fun j => (par j,a.pin (edge j))⟩
  let b := fun i => !decide (∃ j, edge j = i)
  refine ⟨b,⟨raw.data,tree⟩,edge,rfl,fun i => ?_,?_,fun j => (ok j).1,fun _ => rfl⟩
  · simp [b]
  · have child (j : Fin n) : a.child d (edge j) = j.succ := by
      rcases (ok j).1 with ⟨l,r⟩ | ⟨l,r⟩
      · simp [Data.child,Data.up,l,r,lower j]
      · simp [Data.child,Data.up,l,r,not_lt_of_ge (lower j).le]
    intro j k eq
    apply Fin.succ_injective
    rw [← child j,eq,child k]

theorem layout_exists (a : Data n e)
    (conn : ∀ f g : Fin (n+1), Walk (fun f g => ∃ i, a.joins i f g) f g) :
    ∃ b : Fin e → Bool, ∃ p, Layout a b p :=
  layout_to_root a fun f => conn f 0

end Mesh
