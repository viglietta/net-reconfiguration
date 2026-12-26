import Bridge.LeafMarked

namespace Bridge.Detour
open SingleCut SingleCut.Marked Leaf
variable {n : Nat}
abbrev Bit (n : Nat) := Fin (n+n)
abbrev State (n : Nat) := Bit n → Bool
def A (i : Fin n) : Bit n := ⟨i.val,by omega⟩
def B (i : Fin n) : Bit n := ⟨n+i.val,by omega⟩
@[simp] theorem aa (i j : Fin n) : A i = A j ↔ i = j := by simp [A,Fin.ext_iff]
@[simp] theorem bb (i j : Fin n) : B i = B j ↔ i = j := by simp [B,Fin.ext_iff]
@[simp] theorem ab (i j : Fin n) : A i ≠ B j := by simp [A,B,Fin.ext_iff]; omega
@[simp] theorem ba (i j : Fin n) : B i ≠ A j := Ne.symm (ab j i)
def Closed (x : State n) := ∀ i, x (A i) = x (B i)
def Ready (x : State n) (i : Fin n) := ∀ j : Fin n, j.val < i.val →
  x (A j) = decide (j.val+1 = i.val) ∧ x (B j) = decide (j.val+1 = i.val)
def Off (x : State n) (k : Nat) := ∀ j : Fin n, j.val < k →
  x (A j) = false ∧ x (B j) = false
def Legal (x : State n) := ∀ i, (x (A i) = true → x (B i) = true) ∧
  (x (A i) = false → x (B i) = true → Ready x i)
theorem ok {x : State n} (h : Closed x) : Legal x := by
  intro i; rw [h i]; grind
abbrev R (n : Nat) := Flip (@Legal n)

def gate (i : Fin n) (k : Bit n) (b : Bool) :=
  Node.orNode (A i,true) (B i,false) (k,b)
def line (i : Fin n) :=
  Node.orNode (A i,false) (B i,true) (B i,true) ::
  (List.finRange n).flatMap fun j =>
    if j.val < i.val then
      [gate i (A j) (decide (j.val+1 = i.val)),gate i (B j) (decide (j.val+1 = i.val))]
    else []
def nodes (n : Nat) := (List.finRange n).flatMap line

theorem sem (n : Nat) : valid (nodes n) = Legal := by
  rw [←models_formula]
  funext x
  apply propext
  have eq (G : List (Node (Bit n))) :
      models (formula G) x ↔ ∀ v ∈ G, models (clauses v) x := by
    rw [models_formula]
    simp only [node_iff,valid]
  rw [eq]
  have cond (p : Prop) [Decidable p] (l : List (Node (Bit n))) :
      (∀ v ∈ (if p then l else []), models (clauses v) x) ↔
      (p → ∀ v ∈ l, models (clauses v) x) := by split <;> simp_all
  simp only [nodes,List.forall_mem_flatMap,List.mem_finRange,forall_const,line,
    List.forall_mem_cons,cond,List.not_mem_nil,false_implies,Legal,Ready]
  apply forall_congr'
  intro i
  cases p : x (A i) <;> cases q : x (B i) <;>
    simp [p,q,gate,clauses,models,exists_or]
end Bridge.Detour
