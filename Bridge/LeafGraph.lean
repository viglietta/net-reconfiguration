import Bridge.LeafMarked
import Bridge.NCLGraph

namespace Bridge.Leaf
open SingleCut SingleCut.Marked NCLGraph
variable {n : Nat}

private def which (i : Fin n) (p : Lit (Fin n) × Nat) : Bool := decide (p.1.1 = i)
private def hit (i : Fin n) (p : Lit (Fin n)) : Bool := decide (p.1 = i)

private theorem clause_le (i : Fin n) (C : Clause (Fin n)) :
    imbalance i C ≤ C.countP (hit i) := by
  have both : occ C i true + occ C i false = C.countP (hit i) := by
    induction C with
    | nil => rfl
    | cons l C ih =>
      obtain ⟨j,b⟩ := l
      unfold occ hit at *
      cases b <;> by_cases eq : j = i <;> simp [eq] at * <;> omega
  unfold imbalance
  omega

private theorem node_le (i : Fin n) (v : Node (Fin n)) :
    ((clauses v).map (imbalance i)).sum ≤ 2 * (ports v).countP (which i) := by
  cases v with
  | orNode a b c =>
    have one := clause_le i [a,b,c]
    simp [hit,clauses,ports,which,List.countP_cons] at *
    omega
  | andNode a b c =>
    have one := clause_le i [a,b]
    have two := clause_le i [a,c]
    simp [hit,clauses,ports,which,List.countP_cons] at *
    omega

private theorem nodes_le (i : Fin n) (G : List (Node (Fin n))) :
    ((formula G).map (imbalance i)).sum ≤ 2 * (G.flatMap ports).countP (which i) := by
  induction G with
  | nil => simp [formula]
  | cons v G ih =>
    unfold formula at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.flatMap_cons,
      List.countP_append,Nat.mul_add]
    exact Nat.add_le_add (node_le i v) ih

private theorem two_ends (i : Fin n) (w : Fin n → Nat) :
    ((List.finRange n).flatMap (ends w)).countP (which i) = 2 := by
  suffices ∀ l : List (Fin n), l.Nodup → i ∈ l →
      (l.flatMap (ends w)).countP (which i) = 2 from
    this _ (List.nodup_finRange _) (List.mem_finRange i)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro nd hi
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.countP_append]
    by_cases eq : j = i
    · subst j
      have z : (l.flatMap (ends w)).countP (which i) = 0 := by
        apply List.countP_eq_zero.mpr
        intro p hp
        obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp hp
        have ne : k ≠ i := by intro e; subst k; contradiction
        simp [ends] at mem
        rcases mem with rfl|rfl <;> simp [which,ne]
      rw [z]
      simp [ends,which]
    · rw [ih nd ((List.mem_cons.mp hi).resolve_left (Ne.symm eq))]
      simp [ends,which,eq]

theorem graph_four (G : Graph) (i : Fin G.edges) :
    ((formula G.I.nodes).map (imbalance i)).sum ≤ 4 := by
  have h := nodes_le i G.I.nodes
  rw [G.incidence.countP_eq (which i),two_ends] at h
  exact h

end Bridge.Leaf
