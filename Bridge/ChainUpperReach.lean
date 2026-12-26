import Bridge.ChainUpperBlock

namespace Bridge.Chain.Cuts.Deck
open ConvexUnfolding MaskAdapter SectionK.Saturation
open SectionH.CountingExterior.ExteriorMesh
open ExteriorFrame Regions SingleCut

noncomputable section
set_option maxHeartbeats 700000
variable {flags : List Bool} {M : Mesh} {es vs : List Nat}
    {mask : List Bool}

private theorem orientation (M : Mesh) (h : List Bool) (hr : RouteValid M h (traversal M h)) :
    ∃ (rank child parent : Nat → Nat),
      (∀ e, e < M.edges.length → h.getD e false = true →
        ((child e = (edgeAt M e).face0 ∧ parent e = (edgeAt M e).face1) ∨
         (child e = (edgeAt M e).face1 ∧ parent e = (edgeAt M e).face0)) ∧
        rank (parent e) < rank (child e)) ∧
      ∀ i j, i < M.edges.length → h.getD i false = true →
        j < M.edges.length → h.getD j false = true → child i = child j → i = j := by
  let r := traversal M h
  change RouteValid M h r at hr
  have inv := hr.2.2.2.2.2.2.1
  have links := hr.2.2.2.2.2.2.2.2.1
  let rank := sourceToOrder r
  let child := fun e =>
    let t := edgeAt M e
    if rank t.face0 < rank t.face1 then t.face1 else t.face0
  let parent := fun e =>
    let t := edgeAt M e
    if rank t.face0 < rank t.face1 then t.face0 else t.face1
  have orientEdge (e : Nat) (he : e < M.edges.length) (onEdge : h.getD e false = true) :
      rank (parent e) < rank (child e) ∧ (visitAt r (rank (child e))).edge = e := by
    obtain ⟨i,hip,hi,edge,_⟩ := route_edge_unique M h r hr e he onEdge
    obtain ⟨lt,_,_,hc⟩ := links i hip hi
    have ic := (inv i hi).2
    have ip := (inv _ (Nat.lt_trans lt hi)).2
    rw [edge] at hc
    rcases hc with ⟨hp,hc,_⟩ | ⟨hp,hc,_⟩
    · simp only [parent,child,rank,hp,hc,ip,ic,lt,↓reduceIte]
      exact ⟨trivial,edge⟩
    · have hn := Nat.not_lt.mpr (Nat.le_of_lt lt)
      simp only [parent,child,rank,hp,hc,ip,ic,hn,↓reduceIte]
      exact ⟨lt,edge⟩
  refine ⟨rank,child,parent,?_,?_⟩
  · intro e he onEdge
    refine ⟨?_, (orientEdge e he onEdge).1⟩
    simp only [child,parent]
    split
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
  · intro i j hi onI hj onJ eq
    have left := (orientEdge i hi onI).2
    rw [eq] at left
    exact left.symm.trans (orientEdge j hj onJ).2

theorem from_route {h : List Bool} (ok : RouteValid M h (traversal M h))
    (nd : es.Nodup) (labels : ∀ e ∈ es, e < M.edges.length)
    (ends : ∀ e ∈ es, first M e ∈ vs ∧ second M e ∈ vs) :
    ∃ r c p, Ranked M vs (live h es) r c p := by
  obtain ⟨r,c,p,order,uniq⟩ := orientation M h ok
  have orient : ∀ e ∈ live h es,
      Hinge.Pair (c e) (p e) (first M e) (second M e) ∧ r (p e) < r (c e) :=
    fun e he => order e (labels e (List.mem_filter.mp he).1) (List.mem_filter.mp he).2
  refine ⟨r,c,p,nd.sublist (List.filter_sublist),?_,fun e he => (orient e he).2,?_,
    fun e he => (orient e he).1⟩
  · intro e he
    obtain ⟨a,b⟩ := ends e (List.mem_filter.mp he).1
    rcases (orient e he).1 with ⟨l,t⟩ | ⟨l,t⟩
    · rw [l,t]; exact ⟨a,b⟩
    · rw [l,t]; exact ⟨b,a⟩
  · intro i hi j hj
    obtain ⟨a,b⟩ := List.mem_filter.mp hi
    obtain ⟨d,f⟩ := List.mem_filter.mp hj
    exact uniq i j (labels i a) b (labels j d) f

variable (g : Join M flags) (ports : ExteriorRoute.Ports g)
    (route : RouteValid M mask (traversal M mask)) (locked : (frame g).Locked mask)
include g ports route locked

theorem joined : (deck g).Joined M mask := by
  have sub := deck_sub g
  have nd := sub.nodup ((frame g).partition.symm.nodup List.nodup_range)
  obtain ⟨_,_,_,r⟩ := from_route route nd
    (fun _ he => (frame g).label (sub.subset he)) (inside g ports)
  exact r.connected (balance g locked)

theorem propagate (P : Nat → Prop) (column : ∀ i ∈ g.patch.faces, P i)
    (seed : ∀ c, c < 3 → mask.getD (g.edge (portIdx c)) false = true →
      P (g.face (I0 (portIdx c)).1))
    (step : ∀ z, z < 2697 → isPortB (E0 z) = false →
      (I0 z).1 < 561 → (I0 z).2 < 561 → mask.getD (g.edge z) false = true →
      (P (g.face (I0 z).1) ↔ P (g.face (I0 z).2))) :
    ∀ i, i < 561 → P (g.face i) := by
  have patch : g.patch.faces ⊆ (deck g).faces := List.subset_append_left _ _
  have move (x y : Nat) (e : Hinge.adj (first M) (second M) (live mask (deck g).edges) x y) :
      P x → P y := by
    obtain ⟨z,hz,matchEdge⟩ := e
    obtain ⟨mem,bit⟩ := List.mem_filter.mp hz
    have sides : P (first M z) ↔ P (second M z) := by
      rcases types g mem with m | ⟨i,rfl,b,u,v,n⟩
      · exact iff_of_true (column _ (g.index.inside z m).1) (column _ (g.index.inside z m).2)
      rcases n with np | ⟨c,hc,rfl⟩
      · have t := step i b np u v bit
        rcases ExteriorRoute.link g i b np with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
        · exact t
        · exact t.symm
      · obtain ⟨j,hj,pair⟩ := ports c hc
        have t := iff_of_true (column _ hj) (seed c hc bit)
        rcases pair with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
        · exact t
        · exact t.symm
    rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sides.mp
    · exact sides.mpr
  have pass (x y : Nat)
      (path : Reach (Hinge.adj (first M) (second M) (live mask (deck g).edges)) x y) :
      P x → P y := by
    induction path with
    | refl => exact id
    | step edge _ ih => exact fun h => ih (move _ _ edge h)
  intro i hi
  obtain ⟨x,hx,_⟩ := ports 0 (by decide)
  exact pass _ _ (joined g ports route locked x (patch hx) _ (on_deck g i hi)) (column x hx)

end
end Bridge.Chain.Cuts.Deck
