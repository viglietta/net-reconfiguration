import Bridge.Quantitative

namespace Bridge.GraphPairs
open SingleCut SingleCut.Marked Complexity ConvexUnfolding NCLGraph Leaf
open Emit.Fixed (word standard drawing)
set_option maxRecDepth 18000
set_option maxHeartbeats 600000

variable {n : Nat}

private def rename (p : Lit (Fin n)) : Lit (Fin (n+1)) := (p.1.succ,p.2)

private def shift : Node (Fin n) → Node (Fin (n+1))
  | .orNode a b c => .orNode (rename a) (rename b) (rename c)
  | .andNode a b c => .andNode (rename a) (rename b) (rename c)

private theorem shifted (vs : List (Node (Fin n))) (u : Fin (n+1) → Bool) :
    Marked.valid (vs.map shift) u ↔ Marked.valid vs (fun i => u i.succ) := by
  have eq (v : Node (Fin n)) : inflow u (shift v) = inflow (fun i => u i.succ) v := by
    cases v <;> rfl
  simp [Marked.valid,eq]

private theorem renamed (vs : List (Node (Fin n))) (i : Fin n) :
    charge (formula (vs.map shift)) i.succ = charge (formula vs) i := by
  have eq : formula (vs.map shift) = (formula vs).map (List.map rename) := by
    induction vs with
    | nil => rfl
    | cons v l ih =>
      change clauses (shift v) ++ formula (l.map shift) = (clauses v ++ formula l).map _
      rw [List.map_append,ih]
      cases v <;> rfl
  rw [eq]
  have localEq (C : Clause (Fin n)) : imbalance i.succ (C.map rename) = imbalance i C := by
    simp [imbalance,occ,List.countP_map,Function.comp_def,rename]
  unfold charge
  rw [List.map_map]
  simp only [Function.comp_def,localEq]

private def zero (x : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases false x

@[simp] private theorem zero_at (x : Fin n → Bool) (i : Fin n) : zero x i.succ = x i := rfl

private def unmark (I : Instance n) : Instance (n+1) where
  nodes := I.nodes.map shift
  start := zero I.start
  marked := 0
  legal := (shifted I.nodes _).mpr I.legal

private def additions (I : Instance n) :=
  (List.finRange n).flatMap fun j =>
    List.replicate (4 - ((formula I.nodes).map (imbalance j)).sum)
      (Node.orNode (j,true) (j,true) (j,false))

variable (G : Graph)

private theorem legality (x : Fin G.edges → Bool) :
    Marked.valid (paddedGraph G).2.nodes x ↔ Marked.valid G.I.nodes x := by
  change Marked.valid (G.I.nodes ++ additions G.I) x ↔ _
  constructor
  · exact fun h v hv => h v (List.mem_append_left _ hv)
  · intro h v hv
    rcases List.mem_append.mp hv with old | new
    · exact h v old
    · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp new
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
      cases hi : x i <;> simp [inflow,incoming,hi]

private abbrev base : Instance G.edges := (paddedGraph G).2

abbrev input : NCLWord.Input := ⟨G.edges+1,unmark (base G)⟩

abbrev Orientation := Fin G.edges → Bool
abbrev State := Sum (Fin (G.edges+1)) Bool → Bool

def read (u : State G) : Orientation G := fun i => u (.inl i.succ)
def put (x : Orientation G) : State G := pack (zero x) false false

private theorem decode {u : State G} (h : models (input G).2.problem.cnf u) :
    Marked.valid G.I.nodes (read G u) := by
  simp only [Instance.problem,models_gate,models_formula] at h
  exact (legality G _).mp ((shifted (paddedGraph G).2.nodes (data u)).mp h.1)

private theorem encode {x : Orientation G} (h : Marked.valid G.I.nodes x) :
    models (input G).2.problem.cnf (put G x) := by
  simp only [Instance.problem,models_gate,models_formula,put]
  apply (resting _ _).mpr
  exact (shifted (paddedGraph G).2.nodes (zero x)).mpr ((legality G x).mpr h)

theorem ten (i : Fin G.edges) :
    charge (input G).2.problem.cnf (.inl i.succ) = 10 := by
  have uniform : Uniform (base G) 4 :=
    Metric.Adjust.padded_uniform ⟨G.edges,G.I⟩ (graph_four G)
  change charge (gate (formula ((base G).nodes.map shift))
    (0,!(zero (base G).start 0))) (.inl i.succ) = 10
  rw [gate_charge_old,renamed,charge,uniform]
  simp [Fin.succ_ne_zero]

private theorem project {u v : State G} {k : Nat} (p : Flips (input G).2.problem u v k) :
    ∃ l, Path G.move (read G u) (read G v) l ∧ 10*l ≤ k := by
  induction p with
  | refl => exact ⟨0,.refl _,Nat.le_refl _⟩
  | @step u v w l e _ ih =>
    obtain ⟨r,q,le⟩ := ih
    obtain ⟨hu,hv,i,diff,same⟩ := e
    by_cases old : ∃ j : Fin G.edges, i = .inl j.succ
    · obtain ⟨j,rfl⟩ := old
      have edge : G.move (read G u) (read G v) :=
        Graph.move_iff.mp ⟨decode G hu,decode G hv,j,diff,fun t ht =>
          same (.inl t.succ) (by simpa using ht)⟩
      rw [cost_eq_charge _ hu hv diff same,ten]
      exact ⟨_,.step edge q,by unfold unitCost; omega⟩
    · have eq : read G u = read G v := funext fun t =>
        same (.inl t.succ) (fun ne => old ⟨t,ne.symm⟩)
      rw [eq]
      exact ⟨r,q,by omega⟩

private theorem lift {x y : Orientation G} {k : Nat} (p : Path G.move x y k) :
    Flips (input G).2.problem (put G x) (put G y) (10*k) := by
  induction p with
  | refl => exact .refl _
  | @step x y z l e _ ih =>
    obtain ⟨a,b,i,diff,same⟩ := Graph.move_iff.mpr e
    have ne : put G x (.inl i.succ) ≠ put G y (.inl i.succ) := diff
    have fix : ∀ j, j ≠ .inl i.succ → put G x j = put G y j := by
      rintro (j|j) nj
      · revert nj
        refine Fin.cases (by intro; rfl) (fun t h => ?_) j
        exact same t (by simpa using h)
      · cases j <;> rfl
    have eq := cost_eq_charge _ (encode G a) (encode G b) ne fix
    rw [ten] at eq
    have h := Walk.step (a:=put G x) ⟨encode G a,encode G b,_,ne,fix⟩ ih
    rw [eq] at h
    rw [unitCost,Nat.mul_add,Nat.mul_one]
    exact h

theorem distance (x y : Orientation G) (b : Nat) :
    Budget (input G).2.problem (put G x) (put G y) b ↔
      ∃ l, Path G.move x y l ∧ 10*l ≤ b := by
  constructor
  · rintro ⟨k,p,le⟩
    obtain ⟨l,q,h⟩ := project G p
    exact ⟨l,q,Nat.le_trans h le⟩
  · rintro ⟨l,p,h⟩
    exact ⟨_,lift G p,h⟩

private theorem size (i : NCLWord.Input) {k : Nat} {bits : Word}
    {D : BinaryTarget.Data} {a z : Masks.Mask k}
    (w : Integral.compile (word i) = Binary.instanceWord bits a z)
    (r : BinaryTarget.parse bits = some D) :
    D.faces.length = 2 * Padded.count i.2.problem + 1798 := by
  obtain ⟨d⟩ := standard.compiled_data i (drawing i)
  have p := (Integral.compile_spec i d).trans (Leaf.pair_eq i.2 d _)
  have e := congrArg Binary.unpack (w.symm.trans p)
  rw [Binary.instanceWord,Binary.instanceWord,Binary.unpack_encode,Binary.unpack_encode] at e
  have key : bits = Integral.writeMesh (word i) := congrArg Prod.fst (Option.some.inj e)
  rw [key] at r
  have h := congrArg List.length ((Integral.mesh_transfer i).labels _ _ d.read r)
  simp only [BinaryTarget.faceLabels,List.length_map] at h
  exact h.symm.trans (SizeGraph.labels d)

private theorem limit : 2 * Padded.count (input G).2.problem + 1798 ≤ 62188 + 414*G.edges := by
  have h := SizeGraph.count_bound (input G).2
  have e : (input G).1 = G.edges + 1 := rfl
  have p : (input G).2.nodes.length ≤ 7 * G.I.nodes.length := by
    change ((base G).nodes.map shift).length ≤ _
    rw [List.length_map]
    exact padded_size G
  have j := G.handshake
  omega

theorem tenfold :
    ∃ (k : Nat) (mesh : Word) (D : BinaryTarget.Data) (N : Orientation G → Masks.Mask k),
      Integral.IntegerMesh mesh ∧ D.faces.length ≤ 62188 + 414*G.edges ∧
      (∀ x y, Marked.valid G.I.nodes x → Marked.valid G.I.nodes y → N x = N y → x = y) ∧
      ∀ x y, Marked.valid G.I.nodes x → Marked.valid G.I.nodes y →
        Exact mesh D (N x) (N y) (fun b => ∃ l, Path G.move x y l ∧ 10*l ≤ b) := by
  obtain ⟨k,w,D,N,code,grid,inj,all⟩ := all_pairs (input G)
  have init := encode G G.I.legal
  have parsed := (all _ _ init init).parsed
  refine ⟨k,w,D,fun x => N (put G x),grid,?_,?_,?_⟩
  · rw [size _ code parsed]
    exact limit G
  · intro x y hx hy eq
    exact congrArg (read G) (inj _ _ (encode G hx) (encode G hy) eq)
  · intro x y hx hy
    exact (all _ _ (encode G hx) (encode G hy)).reprice (distance G x y)

end Bridge.GraphPairs
