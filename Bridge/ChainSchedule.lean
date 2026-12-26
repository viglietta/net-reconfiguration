import Bridge.ChainPatch
import Bridge.RowSchedule
import Bridge.ColumnStars

namespace Bridge.Chain.Patch
open SingleCut Plan Padded RowSchedule ColumnStars
open ConvexUnfolding.SectionC SourceReferenceGradients SourcePlacement
open ConvexUnfolding.RationalArea (Q3)
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

def mark : Point d → Bool
  | .Q _ => true
  | _ => false

def emit : Point d → List (Point d)
  | .Q l => [.Q l,.Y l]
  | v => [v]

theorem schedule :
    (column d).map (mark d) = false::Sequence.flags d ∧
    (column d).flatMap (emit d) = Sequence.order d := by
  have all (gs : List (Step d)) :
      ((gs.flatMap Stage.verts).filter (onColumn d)).map (mark d) = gs.flatMap Stage.flags ∧
      ((gs.flatMap Stage.verts).filter (onColumn d)).flatMap (emit d) = gs.flatMap Stage.verts := by
    induction gs with
    | nil => simp
    | cons v gs ih =>
      cases v <;> simp [Stage.verts,Stage.flags,List.filter_cons,onColumn,mark,emit,ih]
  have both := all (steps d)
  rw [column,← verts,← flags]
  simp [List.filter_cons,onColumn,mark,emit,both]

theorem distinct : (column d).Nodup :=
  (List.nodup_cons.mp (List.nodup_cons.mp (Sequence.full d)).2).2.filter _

theorem idx (pre post : List (Point d)) (v : Point d)
    (e : column d = pre ++ v::post) : index d v = pre.length := by
  classical
  have nd := distinct d
  rw [e] at nd
  have h : v ∉ pre := fun h =>
    (List.nodup_append.mp nd).2.2 _ h _ (List.mem_cons_self) rfl
  rw [index,e,List.idxOf_append]
  simp [h]

private theorem length_emit (vs : List (Point d)) :
    (vs.flatMap (emit d)).length = vs.length + (vs.map (mark d)).count true := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases v <;> simp [emit,mark,ih] <;> omega

theorem number (pre post : List (Point d)) (v : Point d)
    (e : column d = pre ++ v::post) :
    Sequence.num d v = next (pre.map (mark d)) := by
  classical
  have in_order : ∃ rs, Sequence.order d = pre.flatMap (emit d) ++ v::rs := by
    rw [← (schedule d).2,e,List.flatMap_append,List.flatMap_cons]
    cases v <;> simp [emit]
  obtain ⟨rs,h⟩ := in_order
  let vs := Vertex.left :: Vertex.right :: pre.flatMap (emit d)
  have eq : Sequence.names d = vs ++ v::rs := by rw [Sequence.names,h]; rfl
  have nd : (Sequence.names d).Nodup := Sequence.full d
  rw [eq] at nd
  have hn : v ∉ vs := fun hv =>
    (List.nodup_append.mp nd).2.2 _ hv _ (List.mem_cons_self) rfl
  have r : Sequence.rank d v = vs.length := by
    rw [Sequence.rank,eq,List.idxOf_append]
    simp [hn]
  simp only [Sequence.num,r,vs,List.length_cons,length_emit,next_eq,List.length_map]
  split <;> omega

def vertex (p q : Nat) (v : Nat) : Q3 :=
  if v = 2 then samplePoint (rootY,0)
  else point d p q ((Sequence.names d).getD (if v < 2 then v else v-1) .left)

theorem decode (v : Point d) :
    vertex d p q (Sequence.num d v) = point d p q v := by
  have k : (if Sequence.num d v < 2 then Sequence.num d v else Sequence.num d v-1) =
      Sequence.rank d v := by
    unfold Sequence.num
    dsimp only
    split <;> first | rfl | split <;> omega
  rw [vertex,ite_eq_right (Sequence.skip d v),k,List.getD,List.getElem?_eq_getElem
    (Sequence.valid_rank d v),Sequence.recover]
  rfl

theorem left : vertex d p q 0 = SourceCurvatureCycle.origin := by
  rw [← Sequence.left d,decode]; rfl

theorem right : vertex d p q 1 = SourceCurvatureCycle.port := by
  rw [← Sequence.right d,decode]; rfl

theorem line_length : (line d p q).length = (column d).length + 1 := by
  have len (xs : List Rat) (y : Rat) : (grid p y xs).length = xs.length := by
    induction xs generalizing y with
    | nil => rfl
    | cons x xs ih => simp [grid,ih]
  have h := congrArg List.length (draw_y p (scale q) (rootY,0) (provisional d p))
  simp only [List.length_map,provisional,len] at h
  rw [line,List.length_cons,samples,provisional,h]

theorem on_column (v : Point d) (hv : v ∈ column d) :
    point d p q v = samplePoint (source d p q v) := by
  obtain ⟨h,c⟩ := List.mem_filter.mp hv
  have nd := Sequence.full d
  have nl := (List.nodup_cons.mp nd).1
  have nr := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  cases v with
  | left => exact False.elim (nl (List.mem_cons_of_mem _ h))
  | right => exact False.elim (nr h)
  | Y => contradiction
  | _ => rfl

theorem following (pre post : List (Point d)) (v : Point d)
    (e : column d = pre ++ v::post) :
    vertex d p q (next (pre.map (mark d))) =
      samplePoint (((line d p q).drop (pre.length+1)).headD (0,0)) := by
  rw [← number d pre post v e,decode,on_column d v (by rw [e]; simp),
    source,window,idx d pre post v e,List.drop_drop]

theorem preceding (pre post : List (Point d)) (e : column d = pre ++ post) :
    vertex d p q (prior (pre.map (mark d))) =
      samplePoint (((line d p q).drop pre.length).headD (0,0)) := by
  cases h : pre.reverse with
  | nil =>
    have : pre = [] := by simpa using congrArg List.reverse h
    subst pre
    rfl
  | cons v vs =>
    have : pre = vs.reverse ++ [v] := by simpa using congrArg List.reverse h
    subst pre
    rw [List.map_append,List.map_singleton,prior_append,List.length_append,List.length_singleton]
    exact following d vs.reverse post v (by simpa using e)

end
end Bridge.Chain.Patch
