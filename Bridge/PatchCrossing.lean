import Bridge.PatchLocations

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter SectionI.Strong PairClasses
open SingleCut Plan Chain ColumnFaces ColumnStars
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 600000

variable {ι : Type} {d : Problem ι} {p q L : Nat}
  {D : BinaryTarget.Data} {M : Mesh} {mask : List Bool} {x y : Column.Triangle}
  (reg : RegisteredPatch.Body D M (Sequence.flags d) id)

private theorem split (h : Routing.At (reg.full.kept mask) (Sequence.flags d))
    (fine : Precision d p q L)
    (hx : x ∈ faces (Sequence.flags d)) (hy : y ∈ faces (Sequence.flags d))
    (apart : Unglued M mask (index D x) (index D y))
    (l : ι × Bool) (v : Padded.Point d) (eq : v = .P l ∨ v = .Q l ∨ v = .Y l)
    (cx : Column.corner x (Sequence.num d v)) (cy : Column.corner y (Sequence.num d v)) :
    ∃ up b c t, Mark d l up (Sequence.num d v) b c t ∧
      Opening (reg.full.kept mask) (Sequence.flags d) up (Sequence.num d v) b c t ∧
      Opposed up (Sequence.num d v) b c t x y := by
  obtain ⟨pre,post,e,m,n⟩ := addresses d fine l
  let P := prior pre
  let X := next pre
  let Z := X+1
  let T := Z+1
  let B := T+1
  have ord : 1 < P ∧ P < X := bounds pre
  have e' : false::Sequence.flags d = (pre++[false]) ++ true::false::post := by simpa using e
  have first : prior (pre++[false]) = X := prior_append pre false
  have second : next (pre++[false]) = Z := by rw [Patch.next_step]; rfl
  have tip := ColumnStars.extra e' (y:=T) first second rfl
  obtain ⟨left,right,brace,u,lw,side⟩ := Routing.split h e
  have same {v : Nat} : reg.full.kept mask v X → reg.full.kept mask X v :=
    reg.full.sym _ _ _
  have changeOrder {v : Nat} {ts us : List Column.Triangle} (st : Star (Sequence.flags d) v ts)
      (eq : ∀ f, f ∈ ts ↔ f ∈ us) : Star (Sequence.flags d) v us :=
    fun f => (st f).trans (eq f)
  rcases eq with rfl|rfl|rfl
  · have nm : Sequence.num d (.P l) = X := m.anchor
    rw [nm] at cx cy ⊢
    refine ⟨true,Z,P,T,m,opening reg ?_ ?_ (by omega) ⟨left.1,right.2⟩
      (same left.2) brace u hx cx hy cy apart⟩
    · apply changeOrder (ColumnStars.upper e (a:=P) (x:=X) (z:=Z) (y:=T) rfl rfl rfl rfl)
      intro f; simp [Group,s1,s2,t1,t2,t3]; grind only
    · apply changeOrder tip
      intro f; simp [Tip,s1,t3]; grind only
  · have nm : Sequence.num d (.Q l) = Z := n.anchor
    rw [nm] at cx cy ⊢
    refine ⟨false,X,B,T,n,opening reg ?_ ?_ (by omega) ⟨right.1,reg.full.sym _ _ _ right.2⟩
      side ⟨Or.symm brace.1,brace.2⟩ lw hx cx hy cy apart⟩
    · apply changeOrder (ColumnStars.lower e' (y:=T) (b:=B) first second rfl rfl)
      intro f; simp [Group,s1,s2,t1,t2,t3]; grind only
    · apply changeOrder tip
      intro f; simp [Tip,s1,t3]; grind only
  · have nm : Sequence.num d (.Y l) = T := m.leaf
    rw [nm] at cx cy
    exact ((extra reg tip (by omega) brace hx cx hy cy).impossible reg hx hy apart).elim

theorem classify (h : Routing.At (reg.full.kept mask) (Sequence.flags d))
    (fine : Precision d p q L) (hx : x ∈ faces (Sequence.flags d)) (hy : y ∈ faces (Sequence.flags d))
    (apart : Unglued M mask (index D x) (index D y)) {v : Nat} (large : 3 ≤ v)
    (cx : Column.corner x v) (cy : Column.corner y v) :
    ∃ l up b c t, Mark d l up v b c t ∧
      Opening (reg.full.kept mask) (Sequence.flags d) up v b c t ∧ Opposed up v b c t x y := by
  have limit := (Patch.coherent _).below x ((face_iff _ _).mp hx) v cx
  rw [Column.size] at limit
  have here : Cuts.Here d v := Cuts.here_iff.mpr ⟨large,by have := Sequence.flags_count d; omega⟩
  obtain ⟨w,mem,rfl⟩ := here
  cases w with
  | P l => exact ⟨l,split reg h fine hx hy apart l _ (.inl rfl) cx cy⟩
  | Q l => exact ⟨l,split reg h fine hx hy apart l _ (.inr (.inl rfl)) cx cy⟩
  | Y l => exact ⟨l,split reg h fine hx hy apart l _ (.inr (.inr rfl)) cx cy⟩
  | _ =>
    exact ((closed d reg h _ (List.mem_filter.mpr ⟨mem,rfl⟩) rfl (by simp) hx cx hy cy).impossible
      reg hx hy apart).elim

theorem routed {n : Nat} (I : Instance n)
    (body : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) :
    Routing.At (body.full.kept (hinges I body a j)) (Sequence.flags I.problem) :=
  Routing.routed (Cuts.frameOf body) (ExteriorRoute.outside body.join) I rfl a j

end
end Bridge.Forward.Fan
