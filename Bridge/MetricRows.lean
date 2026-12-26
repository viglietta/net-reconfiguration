import Bridge.RowSchedule

namespace Bridge.Metric
open SingleCut Plan RowSchedule
variable {ι J : Type} {s : Nat}

def group : Vertex ι J s → Option (Sum (ι × Bool) J)
  | .P l | .Q l | .Y l => some (.inl l)
  | .ordinary j => some (.inr j)
  | _ => none

def separated (u v : Vertex ι J s) :=
  group u = none ∨ group v = none ∨ group u = group v

theorem separated.symm {u v : Vertex ι J s} (h : separated u v) : separated v u := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h.symm)

def safe (r : Row ι J s) := separated r.ends.1 r.ends.2

private theorem safeStage (u : Spine ι J s) (g : Stage ι J s)
    (sep : group u.val = none ∨ group g.tip.val = none) :
    ∀ r ∈ g.rows u, safe r := by
  cases g with
  | pair l =>
    have h := sep.resolve_right (by simp [Stage.tip,group])
    simp [Stage.rows,safe,separated,Row.ends,root,group]
    exact Or.inl h
  | item j =>
    have h := sep.resolve_right (by simp [Stage.tip,group])
    simp [Stage.rows,safe,separated,Row.ends,root,group]
    exact Or.inl h
  | pad | last => simp [Stage.rows,safe,separated,Row.ends,group]

private theorem safeRun (ps : List (Fin s)) (gs : List (Stage ι J s))
    (count : gs.length ≤ ps.length) (u : Spine ι J s) :
    ∀ r ∈ run u (Sequence.interleave (ps.map Stage.pad) (gs.map fun g => [g]) ++ [.last]), safe r := by
  induction gs generalizing ps u with
  | nil =>
    simp only [List.map_nil, Sequence.interleave]
    induction ps generalizing u with
    | nil =>
      simpa only [List.map_nil, List.nil_append,run,List.append_nil] using
        safeStage u (.last) (.inr rfl)
    | cons p ps ih =>
      rw [List.map_cons,List.cons_append,run,List.forall_mem_append]
      exact ⟨safeStage _ _ (.inr rfl),ih (Nat.zero_le _) _⟩
  | cons g gs ih =>
    cases ps with
    | nil => simp at count
    | cons p ps =>
      rw [List.map_cons,List.map_cons,Sequence.interleave,List.cons_append,List.cons_append,List.nil_append,
        List.cons_append,run,run,List.forall_mem_append,List.forall_mem_append]
      exact ⟨safeStage _ _ (.inr rfl),safeStage _ _ (.inl rfl), ih _ (by simpa using count) _⟩

variable {d : Problem ι} {m : Nat} {t : Padded.Labels d m}

theorem safeRows : ∀ r ∈ rows d, safe r := by
  let gs : List (RowSchedule.Step d) := d.labels.map Stage.pair ++ (Slots.items d.cnf).map Stage.item
  have cnt : gs.length ≤ (List.finRange (Padded.s d)).length := by
    simp only [gs,List.length_append,List.length_map,List.length_finRange]
    exact Nat.le_of_succ_le (Padded.sizes d).1
  have k := safeRun _ gs cnt ⟨.first,trivial⟩
  simp only [gs,List.map_append,List.map_map,Function.comp_def] at k
  rw [rows,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
  exact ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl,k⟩

theorem edge_group (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows d)
    {mask : Masks.Mask m} {u v : Padded.Point d} (h : t.adj mask u v) : separated u v := by
  obtain ⟨e,h,_,eq⟩ := h
  have ok := safeRows _ (rows e h)
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ok
  · exact separated.symm ok

end Bridge.Metric
