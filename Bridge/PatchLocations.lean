import Bridge.PatchSlit

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter SectionI.Strong PairClasses
open SingleCut Plan Chain Chain.Patch ColumnFaces ColumnStars
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

variable {ι : Type} (d : Problem ι) {p q L : Nat}
  {D : BinaryTarget.Data} {M : Mesh} {mask : List Bool} {x y : Column.Triangle}
  (reg : RegisteredPatch.Body D M (Sequence.flags d) id)

def center (l : ι × Bool) (up : Bool) : Padded.Point d := if up then .P l else .Q l

structure Mark (l : ι × Bool) (up : Bool) (a b c t : Nat) : Prop where
  anchor : Sequence.num d (center d l up) = a
  pair : Sequence.num d (center d l (!up)) = b
  leaf : Sequence.num d (.Y l) = t
  next : ∃ v ∈ column d, Sequence.num d v = c ∧
    if up then Chain.index d (.P l) = Chain.index d v + 1
    else Chain.index d v = Chain.index d (.Q l) + 1

theorem next_plain (pre post : List (Padded.Point d)) (v b : Padded.Point d)
    (e : column d = pre ++ v::b::post) (no : ∀ l, v ≠ .P l) : mark d b = false := by
  cases b with
  | Q l =>
    have ie := idx d pre _ v e
    have k := idx d (pre ++ [v]) post (.Q l) (by simpa using e)
    rw [consecutive,List.length_append,List.length_singleton] at k
    have hp : Vertex.P l ∈ column d := by
      obtain ⟨_,_,hp⟩ := pair_in_column d l
      rw [hp]; simp
    have hv : v ∈ column d := by rw [e]; simp
    classical
    apply False.elim
    apply no l
    have eq : (column d).idxOf v = (column d).idxOf (.P l) := by
      change Chain.index d v = Chain.index d (.P l)
      omega
    have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
    have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hp)
    exact a.symm.trans ((by simp only [eq] : (column d)[(column d).idxOf v]'(List.idxOf_lt_length_iff.mpr hv) =
      (column d)[(column d).idxOf (.P l)]'(List.idxOf_lt_length_iff.mpr hp)).trans b)
  | _ => rfl

theorem tip_index (l : ι × Bool) :
    Sequence.num d (.Y l) = Sequence.num d (.Q l) + 1 := by
  obtain ⟨pre,post,e⟩ := pair_in_column d l
  let before := Vertex.left :: Vertex.right :: (pre.flatMap (emit d) ++ [.P l])
  have full : Sequence.names d = before ++ .Q l::.Y l::(post.flatMap (emit d)) := by
    rw [Sequence.names,← (schedule d).2,e,List.flatMap_append]
    simp [before,emit]
  have hl : before.length < (Sequence.names d).length := by simp [full]
  have hr : before.length+1 < (Sequence.names d).length := by simp [full]
  have a := Sequence.onto d _ hl
  have b := Sequence.onto d _ hr
  rw [show (Sequence.names d)[before.length] = .Q l by simp [full]] at a
  rw [show (Sequence.names d)[before.length+1] = .Y l by simp [full]] at b
  have low : 2 ≤ before.length := by simp [before]
  simp only [Sequence.num,a,b,ite_eq_right (by omega : ¬before.length < 2),
    ite_eq_right (by omega : ¬before.length + 1 < 2)]

theorem addresses (fine : Precision d p q L) (l : ι × Bool) :
    ∃ pre post, false::Sequence.flags d = pre ++ false::true::false::post ∧
      Mark d l true (next pre) (next pre+1) (prior pre) (next pre+2) ∧
      Mark d l false (next pre+1) (next pre) (next pre+3) (next pre+2) := by
  obtain ⟨pre,post,e⟩ := pair_in_column d l
  obtain ⟨a,x,z,b,cs,w,_⟩ := group d fine l
  have len := congrArg List.length w
  simp only [window,List.length_drop,line_length,idx d pre _ _ e,e,List.length_append,
    List.length_cons] at len
  cases post with
  | nil => simp at len; omega
  | cons v post =>
    let t := pre.map (mark d)
    let X := next t
    have np : Sequence.num d (.P l) = X := number d pre _ _ e
    have nq : Sequence.num d (.Q l) = X+1 := by
      rw [number d (pre++[.P l]) (v::post) _ (by simpa using e),
        List.map_append,List.map_singleton,next_step]
      rfl
    have ny : Sequence.num d (.Y l) = X+2 := (tip_index d l).trans (congrArg Nat.succ nq)
    have hv := next_plain d (pre++[.P l]) post (.Q l) v (by simpa using e) (by simp)
    have flags := (schedule d).1.symm
    rw [e,List.map_append,List.map_cons,List.map_cons,List.map_cons,hv] at flags
    refine ⟨t,post.map (mark d),flags,⟨np,nq,ny,?_⟩,⟨nq,np,ny,?_⟩⟩
    · cases h : pre.reverse with
      | nil =>
        have : pre = [] := by simpa using congrArg List.reverse h
        rw [this] at e
        simp [column,Sequence.order,List.filter_cons,onColumn] at e
      | cons u us =>
        have cut : pre = us.reverse ++ [u] := by simpa using congrArg List.reverse h
        have g : column d = us.reverse ++ u::.P l::.Q l::v::post := by simpa [cut] using e
        refine ⟨u,by rw [g]; simp,?_,?_⟩
        · unfold t
          rw [number d us.reverse _ _ g,cut,List.map_append,List.map_singleton,prior_append]
        · rw [idx d _ _ _ g,idx d _ _ _ e,cut,List.length_append,List.length_singleton]
          rfl
    · have g : column d = ((pre++[.P l])++[.Q l]) ++ v::post := by simpa using e
      refine ⟨v,by rw [g]; simp,?_,?_⟩
      · rw [number d _ _ _ g,List.map_append,List.map_singleton,next_step,
          List.map_append,List.map_singleton,next_step]
        rfl
      · change Chain.index d v = Chain.index d (.Q l) + 1
        rw [idx d _ _ _ g,idx d (pre++[.P l]) (v::post) (.Q l) (by simpa using e),
          List.length_append,List.length_singleton]

theorem closed (h : Routing.At (reg.full.kept mask) (Sequence.flags d)) (v : Padded.Point d)
    (m : v ∈ column d) (plain : mark d v = false) (no : ∀ l, v ≠ .P l)
    (hx : x ∈ faces (Sequence.flags d)) (cx : Column.corner x (Sequence.num d v))
    (hy : y ∈ faces (Sequence.flags d)) (cy : Column.corner y (Sequence.num d v)) :
    Same D M mask (Sequence.num d v) x y := by
  obtain ⟨pre,post,e⟩ := List.append_of_mem m
  rw [number d _ _ _ e] at cx cy ⊢
  have flags := (schedule d).1.symm
  rw [e,List.map_append,List.map_cons,plain] at flags
  cases post with
  | nil => exact terminal reg h flags hx cx hy cy
  | cons b post =>
    rw [List.map_cons,next_plain d pre post v b e no] at flags
    exact ordinary reg h flags hx cx hy cy

end
end Bridge.Forward.Fan
