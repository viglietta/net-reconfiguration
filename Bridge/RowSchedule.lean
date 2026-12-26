import Bridge.SequenceNumbers

namespace Bridge.RowSchedule
open SingleCut Spokes Plan
variable {ι J : Type} {s : Nat}

inductive Stage (ι J : Type) (s : Nat)
  | pad (i : Fin s)
  | pair (l : ι × Bool)
  | item (j : J)
  | last

abbrev Spine (ι J : Type) (s : Nat) := {v : Vertex ι J s // core v}

namespace Stage
def verts : Stage ι J s → List (Vertex ι J s)
  | .pad i => [.spacer i]
  | .pair l => [.P l,.Q l,.Y l]
  | .item j => [.ordinary j]
  | .last => [.last]

def flags : Stage ι J s → List Bool
  | .pair _ => [false,true]
  | _ => [false]

def tip : Stage ι J s → Spine ι J s
  | .pad i => ⟨.spacer i,trivial⟩
  | .pair l => ⟨.Q l,trivial⟩
  | .item j => ⟨.ordinary j,trivial⟩
  | .last => ⟨.last,trivial⟩

def rows (u : Spine ι J s) : Stage ι J s → List (Row ι J s)
  | .pad i =>
    [.link .left (.spacer i) trivial trivial, .support i,
     .link u.val (.spacer i) u.property trivial]
  | .pair l =>
    [.pick (.pair l .P) true, .pick (.pair l .P) false,
     .link u.val (.P l) u.property trivial,
     .pick (.pair l .Q) true, .pick (.pair l .Q) false,
     .link (.P l) (.Q l) trivial trivial,
     .pick (.pair l .Y) true, .brace l, .pick (.pair l .Y) false]
  | .item j =>
    [.pick (.ordinary j) true, .pick (.ordinary j) false,
     .link u.val (.ordinary j) u.property trivial]
  | .last =>
    [.link .left .last trivial trivial, .finish, .link u.val .last u.property trivial]

end Stage

def run (u : Spine ι J s) : List (Stage ι J s) → List (Row ι J s)
  | [] => []
  | v :: rest => v.rows u ++ run v.tip rest

def arrange (ps : List (Fin s)) (ls : List (ι × Bool)) (js : List J) : List (Stage ι J s) :=
  Sequence.interleave (ps.map Stage.pad)
    (ls.map (fun l => [.pair l]) ++ js.map (fun j => [.item j])) ++ [.last]

theorem arranged (ps : List (Fin s)) (ls : List (ι × Bool)) (js : List J) :
    (arrange ps ls js).Perm
      (ps.map Stage.pad ++ (ls.map Stage.pair ++ js.map Stage.item) ++ [.last]) := by
  unfold arrange
  have singles {X Y : Type} (f : X → Y) (l : List X) :
      (l.map (fun x => [f x])).flatten = l.map f := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  apply List.Perm.append_right
  apply (Sequence.interleave_perm _ _).trans
  rw [List.flatten_append,singles,singles]

private theorem verts_interleave (ps : List (Fin s)) (gs : List (Stage ι J s)) :
    (Sequence.interleave (ps.map Stage.pad) (gs.map (fun g => [g]))).flatMap Stage.verts =
    Sequence.interleave (ps.map Vertex.spacer) (gs.map Stage.verts) := by
  induction gs generalizing ps with
  | nil =>
    simp only [List.map_nil,Sequence.interleave]
    induction ps with
    | nil => rfl
    | cons a ps ih => simp [Stage.verts,ih]
  | cons g gs ih =>
    cases ps with
    | nil =>
      have singles : ((g :: gs).map fun x => [x]).flatten = g :: gs := by
        have run (xs : List (Stage ι J s)) : (xs.map fun x => [x]).flatten = xs := by
          induction xs with
          | nil => rfl
          | cons _ _ h => simp [h]
        exact run _
      change ((g :: gs).map fun x => [x]).flatten.flatMap Stage.verts =
        ((g :: gs).map Stage.verts).flatten
      rw [singles,List.flatMap_def]
    | cons x ps => simp [Sequence.interleave,Stage.verts,ih]

theorem arranged_verts (ps : List (Fin s)) (ls : List (ι × Bool)) (js : List J) :
    (arrange ps ls js).flatMap Stage.verts =
      Sequence.interleave (ps.map Vertex.spacer)
        (ls.map (fun l => [.P l,.Q l,.Y l]) ++ js.map (fun j => [.ordinary j])) ++ [.last] := by
  have eq := verts_interleave ps (ls.map Stage.pair ++ js.map Stage.item)
  simp only [List.map_append,List.map_map,Function.comp_def,Stage.verts] at eq
  rw [arrange,List.flatMap_append,eq]
  rfl

private theorem ordinary_flags (ps : List (Fin s)) (js : List J) (enough : js.length ≤ ps.length) :
    (arrange (ι := ι) ps [] js).flatMap Stage.flags =
      List.replicate (ps.length + js.length + 1) false := by
  induction js generalizing ps with
  | nil =>
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      specialize ih (Nat.zero_le _)
      simp only [arrange,List.map_nil,List.nil_append,Sequence.interleave,List.map_cons,
        List.cons_append,List.flatMap_cons,Stage.flags,List.length_nil,Nat.add_zero] at ih ⊢
      rw [ih,List.length_cons,List.replicate_succ]
      rfl
  | cons j js ih =>
    cases ps with
    | nil => simp at enough
    | cons p ps =>
      have rest := ih ps (by simpa using enough)
      change false :: false :: (arrange (ι := ι) ps [] js).flatMap Stage.flags = _
      rw [rest,List.length_cons,List.length_cons,
        show ps.length + 1 + (js.length + 1) + 1 = ps.length + js.length + 1 + 1 + 1 by omega,
        ← List.replicate_succ,← List.replicate_succ]

theorem arranged_flags (ps : List (Fin s)) (ls : List (ι × Bool)) (js : List J)
    (enough : ls.length + js.length ≤ ps.length) :
    (arrange ps ls js).flatMap Stage.flags =
      (List.replicate ls.length [false,false,true]).flatten ++
      List.replicate (ps.length - ls.length + js.length + 1) false := by
  induction ls generalizing ps with
  | nil => exact ordinary_flags ps js (by simpa using enough)
  | cons l ls ih =>
    cases ps with
    | nil => simp at enough
    | cons p ps =>
      simp only [List.length_cons] at enough
      have rest := ih ps (by omega)
      change false :: false :: true :: (arrange ps ls js).flatMap Stage.flags = _
      rw [rest,List.length_cons,List.length_cons,Nat.add_sub_add_right,List.replicate_succ]
      rfl

noncomputable section
variable (d : Problem ι)

abbrev Step := Stage ι (Slots.Item d.cnf) (Padded.s d)
abbrev Entry := Row ι (Slots.Item d.cnf) (Padded.s d)

def steps : List (Step d) := arrange (List.finRange (Padded.s d)) d.labels (Slots.items d.cnf)
def rows : List (Entry d) :=
  .start :: .link .right .first trivial trivial :: .outside false ::
    run ⟨.first,trivial⟩ (steps d)

theorem verts : Vertex.first :: (steps d).flatMap Stage.verts = Sequence.order d := by
  rw [steps,arranged_verts]
  rfl

theorem flags : (steps d).flatMap Stage.flags = Sequence.flags d := by
  have s := (Padded.sizes d).1
  unfold Padded.groupCount at s
  rw [steps,arranged_flags _ _ _ (by rw [List.length_finRange]; omega),List.length_finRange]
  unfold Sequence.flags Padded.groupCount
  rw [show Padded.s d - d.labels.length + (Slots.items d.cnf).length + 1 =
    2*(Slots.items d.cnf).length + (Padded.s d -
    (d.labels.length + (Slots.items d.cnf).length)) + 1 by omega]

theorem present (v : Step d) : v ∈ steps d := by
  unfold steps
  apply (arranged _ _ _).mem_iff.mpr
  cases v <;> simp [d.label_mem,Slots.allItems]

private theorem member {v : Stage ι J s} {r : Row ι J s} {gs : List (Stage ι J s)}
    (h : v ∈ gs) (all : ∀ u, r ∈ v.rows u) (u : Spine ι J s) : r ∈ run u gs := by
  induction gs generalizing u with
  | nil => contradiction
  | cons g gs ih =>
    rw [run,List.mem_append]
    rcases List.mem_cons.mp h with rfl|tail
    · exact .inl (all _)
    · exact .inr (ih tail _)

theorem pick (z : Site ι (Slots.Item d.cnf)) (b : Bool) : Row.pick z b ∈ rows d := by
  unfold rows
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  cases z with
  | pair l p =>
    apply member (present d (.pair l))
    intro u
    cases p <;> cases b <;> simp [Stage.rows]
  | ordinary j =>
    apply member (present d (.item j))
    intro u
    cases b <;> simp [Stage.rows]

theorem support (i : Fin (Padded.s d)) : Row.support i ∈ rows d :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (member (present d (.pad i)) (fun u => by simp [Stage.rows]) _)))

theorem finish : Row.finish ∈ rows d :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (member (present d .last) (fun u => by simp [Stage.rows]) _)))

end
end Bridge.RowSchedule
