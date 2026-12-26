import RouteAdjacency
import ConvexUnfolding.Development.MaskTreeBridge

namespace NetSpace.Triangle.Input
open Bridge ConvexUnfolding Bloom.Search
open ConvexUnfolding.MaskAdapter

variable (x : Input) (a : x.Cut) {n : Nat} (d : _root_.Mesh.Data n x.mesh.edges.length)
    (size : n+1 = x.mesh.faces.length)
    (left : ∀ i, (d.left i).val = x.mesh.edges[i.val].face0)
    (right : ∀ i, (d.right i).val = x.mesh.edges[i.val].face1)

include size left right

theorem layout_connected {p : Packet n} (h : _root_.Mesh.Layout d a p) :
    MaskConnected x.mesh (hinges a) := by
  have reach (f : Fin (n+1)) :
      ConnectedDevelopment.Reach (Adjacent x.mesh (hinges a)) 0 f.val := by
    suffices ∀ k : Nat, ∀ u : Fin (n+1), Mesh.levels p u ≤ k →
        ConnectedDevelopment.Reach (Adjacent x.mesh (hinges a)) 0 u.val from this _ f (le_refl _)
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u hk
      cases u using Fin.cases with
      | zero => exact .refl
      | succ j =>
        have lt : Mesh.levels p (p.tree.parent j) < k := by
          simp [Mesh.levels,p.tree.step] at hk
          exact hk
        exact .step (ih _ lt _ (le_refl _))
          ((x.layout_adjacent_iff a d left right h _ _).mpr ⟨j,.inl ⟨rfl,rfl⟩⟩)
  intro f hf
  exact reach ⟨f,by rwa [size]⟩

theorem route_layout {r : List Visit} (ok : RouteValid x.mesh (hinges a) r) :
    ∃ p, _root_.Mesh.Layout d a p := by
  obtain ⟨_,len,rl,root,_,_,back,fwd,links,coverage⟩ := ok
  let z (f : Fin (n+1)) := sourceToOrder r f.val
  have get (f : Fin (n+1)) : z f < r.length ∧ (visitAt r (z f)).source = f.val :=
    fwd _ (by rw [← size]; exact f.isLt)
  have zero : z 0 = 0 := by
    unfold z
    simpa only [root,Fin.val_zero] using (back 0 rl).2
  have step (k : Nat) (pos : 0 < k) (lim : k < r.length)
      (i : Fin x.mesh.edges.length) (ei : (visitAt r k).edge = i.val) :
      a i = false ∧ z (d.left i) ≠ z (d.right i) ∧
        (d.child z i).val = (visitAt r k).source := by
    obtain ⟨hp,_,hb,matchEdge⟩ := links k pos lim
    rw [ei] at hb matchEdge
    rw [x.edge_at i] at matchEdge
    refine ⟨(x.retained_at a i).mp hb,?_⟩
    have hp' := (back _ (lt_trans hp lim)).2
    have hk := (back _ lim).2
    rcases matchEdge with ⟨l,t,_⟩ | ⟨l,t,_⟩
    · have l' := (left i).trans l
      have t' := (right i).trans t
      have hl : z (d.left i) = (visitAt r k).parent := by unfold z; rw [l',hp']
      have ht : z (d.right i) = k := by unfold z; rw [t',hk]
      simp only [Mesh.Data.child,Mesh.Data.up,hl,ht,decide_eq_true_eq,ite_eq_left hp]
      exact ⟨ne_of_lt hp,t'⟩
    · have l' := (right i).trans l
      have t' := (left i).trans t
      have hl : z (d.right i) = (visitAt r k).parent := by unfold z; rw [l',hp']
      have ht : z (d.left i) = k := by unfold z; rw [t',hk]
      simp only [Mesh.Data.child,Mesh.Data.up,hl,ht,decide_eq_true_eq,ite_eq_right (not_lt_of_ge hp.le)]
      exact ⟨ne_of_gt hp,t'⟩
  have good : Mesh.Good d a z := by
    refine Mesh.good_iff.mpr ⟨zero,?_,?_⟩
    · intro i ha
      obtain ⟨k,hk,lim,ei⟩ := coverage i.val i.isLt ((x.retained_at a i).mpr ha)
      exact (step k hk lim i ei).2.1
    · intro j
      let k := z j.succ
      obtain ⟨lim,src⟩ := get j.succ
      have pos : 0 < k := by
        apply Nat.pos_of_ne_zero
        intro he
        change (visitAt r k).source = j.succ.val at src
        rw [he,root,Fin.val_succ] at src
        omega
      let b : Fin x.mesh.edges.length := ⟨(visitAt r k).edge,(links k pos lim).2.1⟩
      refine ⟨b,fun i => ?_⟩
      constructor
      · rintro ⟨ha,hc⟩
        obtain ⟨t,ht,lt,ei⟩ := coverage i.val i.isLt ((x.retained_at a i).mpr ha)
        have same : t = k := by
          rw [← (back t lt).2,← (step t ht lt i ei).2.2,hc]
        apply Fin.ext
        rw [← ei,same]
      · rintro rfl
        have act := step k pos lim b rfl
        exact ⟨act.1,Fin.ext (act.2.2.trans src)⟩
  have bound (f : Fin (n+1)) : z f ≤ n := by
    have := (get f).1
    omega
  obtain ⟨p,edge,h,_⟩ := Mesh.rooted good bound
  exact ⟨p,edge,h⟩

theorem tree_iff_layout :
    (hinges a).count true + 1 = x.mesh.faces.length ∧ MaskConnected x.mesh (hinges a) ↔
      ∃ p, _root_.Mesh.Layout d a p := by
  constructor
  · rintro ⟨count,conn⟩
    exact x.route_layout a d size left right (traversal_valid_of_connected _ _
      (BinaryTarget.meshFromData_valid _ _ x.good) (hingeCount a) conn count)
  · rintro ⟨p,h⟩
    exact ⟨by rw [Mesh.layout_count h,size], x.layout_connected a d size left right h⟩

end NetSpace.Triangle.Input
