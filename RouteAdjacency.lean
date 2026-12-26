import HardHull
import MeshCorrect

namespace Mesh
open Bloom.Search
variable {n e : Nat} {d : Data n e} {a : Fin e → Bool} {p : Packet n}

theorem layout_joins (h : Layout d a p) (f g : Fin (n+1)) :
    (∃ i, a i = false ∧ d.joins i f g) ↔
    ∃ j, (p.tree.parent j = f ∧ j.succ = g) ∨ (p.tree.parent j = g ∧ j.succ = f) := by
  obtain ⟨edge,h⟩ := h
  constructor
  · rintro ⟨i,k,c⟩
    obtain ⟨j,rfl⟩ := (h.retained i).mp k
    refine ⟨j,?_⟩
    rcases h.incidence j with ⟨l,r⟩ | ⟨l,r⟩ <;>
      simp only [Data.joins,l,r] at c
    · exact c
    · exact c.elim (fun t => .inr t.symm) (fun t => .inl t.symm)
  · rintro ⟨j,c⟩
    refine ⟨edge j,(h.retained _).mpr ⟨j,rfl⟩,?_⟩
    rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.incidence j
    · exact (h.incidence j).symm

theorem layout_count (h : Layout d a p) : (Bridge.hinges a).count true = n := by
  obtain ⟨edge,h⟩ := h
  let s := (List.finRange e).filter (fun i => !(a i))
  have eq : (Bridge.hinges a).count true = s.length := by
    rw [Bridge.hinges,List.ofFn_eq_map,List.count_eq_length_filter,List.filter_map,List.length_map]
    simp [Function.comp_def,s]
  have perm : s.Perm ((List.finRange n).map edge) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange e).filter _)
      ((List.nodup_finRange n).map h.distinct)).mpr
    intro i
    simpa [s] using h.retained i
  exact eq.trans (perm.length_eq.trans (by simp))

end Mesh

namespace NetSpace.Triangle.Input
open Bridge ConvexUnfolding Bloom.Search
open ConvexUnfolding.MaskAdapter

theorem retained_at (x : Input) (a : x.Cut) (i : Fin x.mesh.edges.length) :
    (hinges a).getD i.val false = true ↔ a i = false := by
  simp only [List.getD,hingeAt,Option.getD_some,Bool.not_eq_true']

theorem edge_at (x : Input) (i : Fin x.mesh.edges.length) :
    edgeAt x.mesh i.val = x.mesh.edges[i.val] :=
  (List.getElem_eq_getD (h:=i.isLt) defaultEdge).symm

theorem retained_adjacent (x : Input) (a : x.Cut) (i : Fin x.mesh.edges.length)
    (ha : a i = false) : Adjacent x.mesh (hinges a)
      x.mesh.edges[i.val].face0 x.mesh.edges[i.val].face1 := by
  exact ⟨i.val,i.isLt,(x.retained_at a i).mpr ha,.inl (by rw [x.edge_at i]; simp)⟩

variable (x : Input) (a : x.Cut) {n : Nat} (d : _root_.Mesh.Data n x.mesh.edges.length)
    (left : ∀ i, (d.left i).val = x.mesh.edges[i.val].face0)
    (right : ∀ i, (d.right i).val = x.mesh.edges[i.val].face1)

include left right in
theorem layout_adjacent_iff {p : Packet n} (h : _root_.Mesh.Layout d a p) (u v : Nat) :
    Adjacent x.mesh (hinges a) u v ↔ ∃ j : Fin n,
      ((p.tree.parent j).val = u ∧ j.succ.val = v) ∨
      ((p.tree.parent j).val = v ∧ j.succ.val = u) := by
  obtain ⟨edge,h⟩ := h
  have step (j : Fin n) :
      (((edgeAt x.mesh (edge j).val).face0 = u ∧ (edgeAt x.mesh (edge j).val).face1 = v) ∨
       ((edgeAt x.mesh (edge j).val).face1 = u ∧ (edgeAt x.mesh (edge j).val).face0 = v)) ↔
      ((p.tree.parent j).val = u ∧ j.succ.val = v) ∨
      ((p.tree.parent j).val = v ∧ j.succ.val = u) := by
    rw [x.edge_at (edge j),← left,← right]
    rcases h.incidence j with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] <;> tauto
  constructor
  · rintro ⟨i,hi,k,c⟩
    obtain ⟨j,he⟩ := (h.retained ⟨i,hi⟩).mp ((x.retained_at a _).mp k)
    refine ⟨j,(step j).mp ?_⟩
    rw [he]
    exact c
  · rintro ⟨j,c⟩
    exact ⟨_,(edge j).isLt,(x.retained_at a _).mpr ((h.retained _).mpr ⟨j,rfl⟩),(step j).mpr c⟩

include left right in
theorem layout_adjacent {p : Packet n} (h : _root_.Mesh.Layout d a p)
    {u v : Nat} (t : Adjacent x.mesh (hinges a) u v) : ∃ j : Fin n,
      ((p.tree.parent j).val = u ∧ j.succ.val = v) ∨
      ((p.tree.parent j).val = v ∧ j.succ.val = u) :=
  (x.layout_adjacent_iff a d left right h u v).mp t

end NetSpace.Triangle.Input
