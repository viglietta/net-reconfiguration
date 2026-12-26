import Bridge.DetourBits
namespace Bridge.Detour
open SingleCut SingleCut.Marked Leaf
variable {n : Nat}

def score (k : Bit n) (xs : List (Node (Bit n))) :=
  ((formula xs).map (imbalance k)).sum
theorem plus (k : Bit n) (xs ys : List (Node (Bit n))) :
    score k (xs ++ ys) = score k xs + score k ys := by
  simp [score,formula]

theorem except (k : Bit n) (f : Fin n → List (Node (Bit n))) (u v : Nat)
    (bound : ∀ i, score k (f i) ≤ v)
    (other : ∀ i, A i ≠ k → B i ≠ k → score k (f i) ≤ u) :
    score k ((List.finRange n).flatMap f) ≤ n*u+v := by
  have regular (l : List (Fin n)) (outside : ∀ j ∈ l, A j ≠ k ∧ B j ≠ k) :
      score k (l.flatMap f) ≤ l.length*u := by
    induction l with
    | nil => simp [score,formula]
    | cons i l ih =>
      have h := outside i (by simp)
      have b := other i h.1 h.2
      specialize ih (fun j hj => outside j (by simp [hj]))
      rw [List.flatMap_cons,plus,List.length_cons,Nat.succ_mul]
      omega
  suffices ∀ l : List (Fin n), l.Nodup → score k (l.flatMap f) ≤ l.length*u+v by
    simpa using this _ (List.nodup_finRange n)
  intro l nd
  induction l with
  | nil => simp [score,formula]
  | cons i l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    specialize ih nd
    rw [List.flatMap_cons,plus,List.length_cons,Nat.succ_mul]
    by_cases e : A i = k ∨ B i = k
    · have h := regular l (by
        intro j hj
        have ne : j ≠ i := by intro eq; subst j; contradiction
        rcases e with rfl|rfl <;> simp [ne])
      have := bound i
      omega
    · have := other i (fun h => e (.inl h)) (fun h => e (.inr h))
      omega

theorem tiny (k : Bit n) (a b c : Lit (Bit n)) :
    score k [.orNode a b c] ≤ 3 := by
  have one (s : Bool) : occ [a,b,c] k s ≤ 3 := List.countP_le_length
  have := one true
  have := one false
  simp only [score,formula,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    clauses,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,imbalance]
  omega

def block (i j : Fin n) :=
  if j.val < i.val then
    [gate i (A j) (decide (j.val+1 = i.val)),gate i (B j) (decide (j.val+1 = i.val))]
  else []

theorem block_le (k : Bit n) (i j : Fin n) : score k (block i j) ≤ 6 := by
  unfold block
  split
  · rw [← List.singleton_append,plus]
    exact Nat.add_le_add (tiny ..) (tiny ..)
  · exact Nat.zero_le _

theorem line_le (k : Bit n) (i : Fin n) : score k (line i) ≤ n*6+3 := by
  have all (l : List (Fin n)) : score k (l.flatMap (block i)) ≤ l.length*6 := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons j l ih =>
      rw [List.flatMap_cons,plus,List.length_cons,Nat.succ_mul]
      have := block_le k i j
      omega
  have e := all (List.finRange n)
  rw [List.length_finRange] at e
  unfold line
  rw [← List.singleton_append,plus,Nat.add_comm]
  exact Nat.add_le_add e (tiny ..)

theorem line_other (k : Bit n) (i : Fin n) (a : A i ≠ k) (b : B i ≠ k) :
    score k (line i) ≤ 6 := by
  have q (j : Fin n) (c : A j ≠ k) (d : B j ≠ k) :
      score k (block i j) ≤ 0 := by
    unfold block
    split
    · simp [score,formula,gate,clauses,imbalance,occ,a,b,c,d]
    · exact Nat.le_refl 0
  have e := except k (block i) 0 6 (block_le k i) q
  simp only [Nat.mul_zero,Nat.zero_add] at e
  unfold line
  rw [← List.singleton_append,plus]
  have z : score k [.orNode (A i,false) (B i,true) (B i,true)] = 0 := by
    simp [score,formula,clauses,imbalance,occ,a,b]
  rw [z,Nat.zero_add]
  exact e

theorem price_bound (k : Bit n) :
    ((formula (nodes n)).map (imbalance k)).sum ≤ 12*n+3 := by
  have h := except k line 6 (n*6+3) (line_le k) (line_other k)
  unfold nodes
  exact Nat.le_trans h (by omega)

end Bridge.Detour
