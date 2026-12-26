import RouteTree

namespace NetSpace.Triangle.Input
open Bridge ConvexUnfolding Bloom.Search
open ConvexUnfolding.MaskAdapter

theorem layout_link (x : Input) (a : x.Cut) {n : Nat} (d : _root_.Mesh.Data n x.mesh.edges.length)
    (left : ∀ i, (d.left i).val = x.mesh.edges[i.val].face0)
    (right : ∀ i, (d.right i).val = x.mesh.edges[i.val].face1)
    {p : Packet n} (h : _root_.Mesh.Layout d a p) {r : List Visit}
    (ok : RouteValid x.mesh (hinges a) r) (k : Nat) (pos : 0 < k) (lim : k < r.length) :
    ∃ j : Fin n, (p.tree.parent j).val = (visitAt r (visitAt r k).parent).source ∧
      j.succ.val = (visitAt r k).source := by
  have root := ok.2.2.2.1
  have links := ok.2.2.2.2.2.2.2.2.1
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have step := links k pos lim
    have below := step.1
    obtain ⟨j,hj | hj⟩ := x.layout_adjacent a d left right h (link_adjacent _ _ _ _ step)
    · exact ⟨j,hj⟩
    · have ne : 0 < (visitAt r k).parent := by
        apply Nat.pos_of_ne_zero
        intro zero
        have eq := hj.2
        rw [zero,root,Fin.val_succ] at eq
        omega
      have lim' := lt_trans below lim
      obtain ⟨i,par,src⟩ := ih _ below ne lim'
      have same : i = j := Fin.succ_injective _ (Fin.ext (src.trans hj.2.symm))
      subst i
      have lt := lt_trans (links _ ne lim').1 below
      have eq := route_source_injective _ _ _ ok _ _ (lt_trans lt lim) lim (par.symm.trans hj.1)
      exact False.elim ((ne_of_lt lt) eq)

end NetSpace.Triangle.Input
