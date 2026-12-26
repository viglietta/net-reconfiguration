import Bridge.MetricPrinted

namespace Bridge.Metric.Adjust
open SingleCut SingleCut.Marked Leaf
open Emit.Fixed (word)
variable {n : Nat}

private def free (j : Fin n) : Node (Fin n) := .orNode (j,true) (j,true) (j,false)

private def score (G : List (Node (Fin n))) (j : Fin n) :=
  ((formula G).map (imbalance j)).sum

private def fill (f : Fin n → Nat) (xs : List (Fin n)) :=
  xs.flatMap fun j => List.replicate (f j) (free j)

private theorem valid_fill (f : Fin n → Nat) (xs : List (Fin n)) (x : Fin n → Bool) :
    Marked.valid (fill f xs) x := by
  intro v h
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
  cases e : x j <;> simp [free,inflow,incoming,e]

private theorem score_append (G H : List (Node (Fin n))) (j : Fin n) :
    score (G ++ H) j = score G j + score H j := by
  simp [score,formula]

private theorem score_one (k : Nat) (i j : Fin n) :
    score (List.replicate k (free i)) j = if j = i then k else 0 := by
  induction k with
  | zero => simp [score,formula]
  | succ k ih =>
    rw [List.replicate_succ,show free i :: List.replicate k (free i) =
      [free i] ++ List.replicate k (free i) from rfl,score_append,ih]
    by_cases eq : j = i
    · subst j
      simp [score,formula,free,clauses,imbalance,occ,Nat.add_comm]
    · simp [score,formula,free,clauses,imbalance,occ,eq,Ne.symm eq]

private theorem score_fill (f : Fin n → Nat) (xs : List (Fin n)) (j : Fin n)
    (nd : xs.Nodup) : score (fill f xs) j = if j ∈ xs then f j else 0 := by
  induction xs with
  | nil => simp [fill,score,formula]
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    change score (List.replicate (f i) (free i) ++ fill f xs) j = _
    rw [score_append,score_one,ih tail]
    by_cases eq : j = i
    · subst j; simp [fresh]
    · simp [eq]

private def extra (I : Instance n) (r : Nat) := fill
    (fun j => r - score I.nodes j) (List.finRange n)

private theorem unchanged (I : Instance n) (r : Nat) :
    Marked.valid (I.nodes ++ extra I r) = Marked.valid I.nodes := by
  funext x
  apply propext
  constructor
  · exact fun h v m => h v (List.mem_append_left _ m)
  · intro h v m
    rcases List.mem_append.mp m with a | a
    · exact h _ a
    · exact valid_fill _ _ x _ a

def pad (i : NCLWord.Input) (r : Nat) : NCLWord.Input :=
  ⟨i.1, {i.2 with
    nodes := i.2.nodes ++ extra i.2 r
    legal := by rw [unchanged]; exact i.2.legal }⟩

theorem pad_length (i : NCLWord.Input) (r : Nat) :
    (pad i r).2.nodes.length ≤ i.2.nodes.length + i.1*r := by
  have bound (xs : List (Fin i.1)) :
      (fill (fun j => r - score i.2.nodes j) xs).length ≤ xs.length*r := by
    induction xs with
    | nil => simp [fill]
    | cons k xs ih =>
      simp only [fill,List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons,
        Nat.succ_mul] at ih ⊢
      omega
  change (i.2.nodes ++ extra i.2 r).length ≤ _
  rw [List.length_append]
  apply Nat.add_le_add_left
  simpa only [List.length_finRange,extra] using bound (List.finRange i.1)

theorem padded_uniform (i : NCLWord.Input) {r : Nat}
    (h : ∀ j, ((formula i.2.nodes).map (imbalance j)).sum ≤ r) :
    Uniform (pad i r).2 r := by
  change ∀ j : Fin i.1, score (i.2.nodes ++ extra i.2 r) j = r
  intro j
  rw [score_append,extra,score_fill _ _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange j)]
  exact Nat.add_sub_of_le (h j)

theorem padded_distance (i : NCLWord.Input) {r : Nat}
    (h : ∀ j, ((formula i.2.nodes).map (imbalance j)).sum ≤ r) :
    Printed (Integral.Adjust.compile (word (pad i r))) (fun b =>
      ∃ y k, Path (Flip (Marked.valid i.2.nodes)) i.2.start y k ∧
        y i.2.marked ≠ i.2.start i.2.marked ∧ (12+2*r)*k + 28 ≤ b) := by
  have p := printed_uniform (pad i r) (padded_uniform i h)
  simp only [pad,unchanged] at p
  exact p

theorem padded_four (i : NCLWord.Input)
    (h : ∀ j, ((formula i.2.nodes).map (imbalance j)).sum ≤ 4) :
    Printed (Integral.Adjust.compile (word (pad i 4))) (fun b =>
      ∃ y k, Path (Flip (Marked.valid i.2.nodes)) i.2.start y k ∧
        y i.2.marked ≠ i.2.start i.2.marked ∧ 20*k + 28 ≤ b) :=
  padded_distance i h

end Bridge.Metric.Adjust
