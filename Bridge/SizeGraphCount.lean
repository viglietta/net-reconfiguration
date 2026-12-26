import Bridge.SizeGraphBounds
import Bridge.LeafGraphDistance

namespace Bridge.SizeGraph
open SingleCut SingleCut.Marked Padded NCLGraph Leaf
noncomputable section
variable {n : Nat}

private theorem slots_formula (G : List (Node (Fin n))) :
    (Slots.labels ((formula G).map (List.map oldLiteral))).length = 2*G.length := by
  induction G with
  | nil => rfl
  | cons v G ih =>
    rw [formula,List.flatMap_cons,List.map_append]
    unfold formula at ih
    cases v <;> simp only [clauses,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      Slots.labels,List.length_append,List.length_map,List.length_range,List.length_cons,
      List.length_nil,ih] <;> omega

theorem slots (I : Instance n) :
    (Slots.items I.problem.cnf).length = 3 + 2*I.nodes.length := by
  rw [Slots.items,List.length_attach]
  change (Slots.labels (gate (formula I.nodes) (I.marked,!(I.start I.marked)))).length = _
  simp only [gate,Slots.labels,List.length_append,List.length_map,List.length_range,List.length_cons,
    List.length_nil,slots_formula]
  omega

theorem vars (I : Instance n) : I.problem.variables.length = n + 2 := by
  change (Instance.vars n).length = _
  simp [Instance.vars]

theorem raw (I : Instance n) : n0 I.problem = 25 + 8*n + 4*I.nodes.length := by
  unfold Padded.n0 Padded.items Padded.groupCount
  rw [slots,labels_length,vars]
  omega

theorem count_bound (I : Instance n) :
    Padded.count I.problem ≤ 3*(10052 + 13*n + 12*I.nodes.length) := by
  have x := bits I.problem
  rw [vars] at x
  have c : I.problem.cnf.length ≤ 2*I.nodes.length+2 := clause_bound I.nodes _
  rw [Padded.count,Dimension.N,Dimension.D_eq,raw]
  omega

theorem face_bound (G : Graph) :
    2 * Padded.count (paddedGraph G).2.problem + 1798 ≤ 62110 + 414*G.edges := by
  have h := count_bound (paddedGraph G).2
  have e : (paddedGraph G).1 = G.edges := rfl
  have p := padded_size G
  have j := G.handshake
  omega

end
end Bridge.SizeGraph
