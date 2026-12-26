import Bridge.SizeGraphCount

namespace Bridge.SizeGraph
open SingleCut SingleCut.Marked Padded NCLGraph Leaf
open Metric.Adjust (pad pad_length)
noncomputable section
variable {n : Nat}

def compact (I : Instance n) :=
  2 * 3 * max 540 (max (I.problem.B.log2 + 1) (n0 I.problem)) + 1798

theorem compact_signed (I : Instance n) :
    compact I ≤ max 5038 (max (1948 + 48*n + 24*I.nodes.length)
      (1960 + 30*n + 48*I.nodes.length)) := by
  have h := bits I.problem
  rw [vars] at h
  have c : I.problem.cnf.length ≤ 2*I.nodes.length + 2 := clause_bound I.nodes _
  rw [compact,raw]
  omega

private def additions (I : Instance n) (r : Nat) :=
  (List.finRange n).flatMap fun j =>
    List.replicate (r - ((formula I.nodes).map (imbalance j)).sum)
      (Node.orNode (j,true) (j,true) (j,false))

private theorem single (I : Instance n) (r : Nat) :
    (formula (additions I r)).length = (additions I r).length := by
  suffices all : ∀ G : List (Node (Fin n)), (∀ v ∈ G, (clauses v).length = 1) →
      (formula G).length = G.length by
    apply all
    intro v h
    obtain ⟨_,_,hv⟩ := List.mem_flatMap.mp h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hv
    rfl
  intro G
  induction G with
  | nil => exact fun _ => rfl
  | cons v G ih =>
    intro h
    specialize ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    change (clauses v ++ formula G).length = _
    rw [List.length_append,h v (by simp),ih,List.length_cons,Nat.add_comm]

theorem pad_clauses (i : NCLWord.Input) (r : Nat) :
    (pad i r).2.problem.cnf.length ≤ 2 * i.2.nodes.length + i.1*r + 2 := by
  have eq : (pad i r).2.problem.cnf.length =
      i.2.problem.cnf.length + (additions i.2 r).length := by
    change (gate (formula (i.2.nodes ++ additions i.2 r)) (i.2.marked,!(i.2.start i.2.marked))).length =
      (gate (formula i.2.nodes) (i.2.marked,!(i.2.start i.2.marked))).length + _
    have split : formula (i.2.nodes ++ additions i.2 r) =
        formula i.2.nodes ++ formula (additions i.2 r) := List.flatMap_append
    simp only [split,gate,List.length_cons,List.length_map,List.length_append,single]
    omega
  have h : (i.2.nodes ++ additions i.2 r).length ≤ i.2.nodes.length + i.1*r := pad_length i r
  rw [List.length_append] at h
  have lim : i.2.problem.cnf.length ≤ 2*i.2.nodes.length+2 := clause_bound i.2.nodes _
  omega

private theorem singleton (a b c : Lit (Fin n)) :
    ∃ i, 0 < imbalance i [a,b,c] := by
  by_cases e : b.1 = a.1
  · by_cases f : c.1 = a.1
    · refine ⟨a.1,?_⟩
      cases ha : a.2 <;> cases hb : b.2 <;> cases hc : c.2 <;>
        simp [imbalance,occ,e,f,ha,hb,hc]
    · refine ⟨c.1,?_⟩
      cases hc : c.2 <;> simp [imbalance,occ,e,Ne.symm f,hc]
  · by_cases f : c.1 = a.1
    · refine ⟨b.1,?_⟩
      cases hb : b.2 <;> simp [imbalance,occ,Ne.symm e,f,hb]
    · refine ⟨a.1,?_⟩
      cases ha : a.2 <;> simp [imbalance,occ,e,f,ha]

private theorem binary (a b : Lit (Fin n)) (ne : a.1 ≠ b.1) :
    ∃ i, 0 < imbalance i [a,b] := by
  refine ⟨a.1,?_⟩
  cases ha : a.2 <;> simp [imbalance,occ,ne.symm,ha]

private theorem nonzero (G : Graph) :
    ∀ C ∈ formula (paddedGraph G).2.nodes, ∃ i, 0 < imbalance i C := by
  change ∀ C ∈ formula (G.I.nodes ++ additions G.I 4), ∃ i, 0 < imbalance i C
  intro C h
  obtain ⟨v,hv,cv⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hv with original|inserted
  · have weight (a : Lit (Fin G.edges)) (z : Nat) (m : (a,z) ∈ ports v) : G.weight a.1 = z := by
      have mem := G.incidence.subset (List.mem_flatMap.mpr ⟨v,original,m⟩)
      obtain ⟨i,_,e⟩ := List.mem_flatMap.mp mem
      simp [ends] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    cases v with
    | orNode a b c =>
      simp [clauses] at cv
      subst C
      exact singleton _ _ _
    | andNode a b c =>
      have wa := weight a 2 (by simp [ports])
      have wb := weight b 1 (by simp [ports])
      have wc := weight c 1 (by simp [ports])
      simp [clauses] at cv
      rcases cv with rfl|rfl
      · exact binary a b (by intro e; rw [e,wb] at wa; contradiction)
      · exact binary a c (by intro e; rw [e,wc] at wa; contradiction)
  · obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp inserted
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    simp [clauses] at cv
    subst C
    exact singleton _ _ _

private theorem aggregate (F : CNF (Fin n))
    (pos : ∀ C ∈ F, ∃ i, 0 < imbalance i C) :
    F.length ≤ ((List.finRange n).map fun i => (F.map (imbalance i)).sum).sum := by
  induction F with
  | nil => exact Nat.zero_le _
  | cons C F ih =>
    specialize ih (fun A h => pos A (List.mem_cons_of_mem _ h))
    have split (xs : List (Fin n)) :
        (xs.map fun i => ((C :: F).map (imbalance i)).sum).sum =
          (xs.map fun i => imbalance i C).sum + (xs.map fun i => (F.map (imbalance i)).sum).sum := by
      induction xs with
      | nil => rfl
      | cons i xs h =>
        simp only [List.map_cons,List.sum_cons] at h ⊢
        omega
    obtain ⟨j,hj⟩ := pos C (by simp)
    have positive (xs : List (Fin n)) (incl : j ∈ xs) : 0 < (xs.map fun i => imbalance i C).sum := by
      induction xs with
      | nil => contradiction
      | cons i xs h =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp incl with rfl|m
        · omega
        · specialize h m; omega
    have one := positive _ (List.mem_finRange j)
    rw [List.length_cons,split]
    omega

theorem compact_clauses (G : Graph) :
    (formula (paddedGraph G).2.nodes).length ≤ 4*G.edges := by
  have uniform : Uniform (paddedGraph G).2 4 :=
    Metric.Adjust.padded_uniform ⟨G.edges,G.I⟩ (graph_four G)
  have h := aggregate _ (nonzero G)
  have eq (xs : List (Fin (paddedGraph G).1)) :
      (xs.map fun i => ((formula (paddedGraph G).2.nodes).map (imbalance i)).sum).sum = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,uniform i,ih,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
  rw [eq,List.length_finRange] at h
  exact h

private theorem nodes (xs : List (Node (Fin n))) : xs.length ≤ (formula xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons v xs ih =>
    change (v :: xs).length ≤ (clauses v ++ formula xs).length
    rw [List.length_cons,List.length_append]
    have a : 1 ≤ (clauses v).length := by cases v <;> simp [clauses]
    omega

theorem compact_graph (G : Graph) :
    2 * 3 * max 540 (max ((paddedGraph G).2.problem.B.log2 + 1)
      (n0 (paddedGraph G).2.problem)) + 1798 ≤ max 5038 (1948 + 144*G.edges) := by
  have x := bits (paddedGraph G).2.problem
  rw [vars] at x
  have c {q : Nat} (I : Instance q) : I.problem.cnf.length = (formula I.nodes).length + 2 := by
    simp [Instance.problem,gate]
  have z := @c (paddedGraph G).1 (paddedGraph G).2
  have e : (paddedGraph G).1 = G.edges := rfl
  have p := nodes (paddedGraph G).2.nodes
  have j := compact_clauses G
  rw [raw]
  omega

end
end Bridge.SizeGraph
