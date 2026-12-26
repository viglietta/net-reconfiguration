import Bridge.EmitSchedule
import Bridge.MetricPorts

namespace Bridge.Integral.Adjust
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps SingleCut.Spokes
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (blockOf blockOf_spec blockOf_polyTime encodeList_append)
open RowSchedule (arrange run Stage Spine)
open Emit
variable {n s : Nat} {F : CNF (Var n)}

def pairTag (x : Word) (p : Part) (b : Bool) : Word :=
  let a := if p = .P then b else !b
  let normal := true :: a :: false :: x
  if x.tail.headD false then
    if x.tail.tail.headD false then if p = .P then normal else [false,b]
    else [false,a]
  else normal

def question (r : Plan.Row (Var n) (Slots.Item F) s) : Word :=
  match r with
  | .pick (.pair l p) b => pairTag (lit l) p b
  | _ => tag r

theorem retain_spec (I : Instance n) (t : Bool)
    (r : Plan.Row (Var n) (Slots.Item I.problem.cnf) s) :
    retain t (pairWords (NCLWord.encode I) (question r)) =
      [!(r.selected (Metric.Adjust.seats I t) (I.problem.switches I.initial))] := by
  cases r with
  | pick z b =>
    cases z with
    | ordinary j =>
      change retain t (pairWords (NCLWord.encode I)
          (tag (s:=s) (F:=I.problem.cnf) (.pick (.ordinary j) b))) = _
      rw [Emit.retain_spec]
      rw [show Emit.assignment I t = Metric.Adjust.assignment I t by rfl,Metric.Adjust.same_slots]
      rfl
    | pair l p =>
      rcases l with ⟨i | x,a⟩
      · have simple : pairTag (lit (Sum.inl i,a)) p b =
            (true :: (if p = .P then b else !b) :: false :: lit (Sum.inl i,a)) := by
          simp [pairTag,lit,key]
        rw [question,simple]
        change retain t (pairWords (NCLWord.encode I)
          (tag (s:=s) (F:=I.problem.cnf) (.pick (.pair (.inl i,a) p) b))) = _
        rw [Emit.retain_spec]
        rfl
      · simp only [retain,selected,secondWord_pair,firstWord_pair]
        cases x <;> cases p <;> cases b <;> cases t <;> cases a <;> rfl
  | _ => simp only [retain,secondWord_pair]; rfl

def block (x : Word) : List Word :=
  let keep := [false,true]
  plain ++ [pairTag x .P true,pairTag x .P false,keep,
    pairTag x .Q true,pairTag x .Q false,keep,pairTag x .Y true,keep,pairTag x .Y false]

theorem pair_polytime (p : Part) (b : Bool) :
    PolyTime (fun w => pairTag (secondWord w) p b) := by
  let a := if p = .P then b else !b
  have normal := cat_poly (const_poly [true,a,false]) secondWord_polyTime
  have k := tail_poly secondWord_polyTime
  exact cond_poly k (cond_poly (tail_poly k)
    (by by_cases e : p = .P
        · subst p; exact normal
        · simp only [e,ite_false]; exact const_poly _)
    (const_poly [false,a])) normal

def pairCode (w : Word) := encodeList (block (secondWord w))

theorem pairCode_poly : PolyTime pairCode := by
  have c := const_poly [false,true]
  have t := pair_poly (pair_polytime .Y true) (pair_poly c
    (pair_poly (pair_polytime .Y false) (const_poly [])))
  have q := pair_poly (pair_polytime .Q true) (pair_poly (pair_polytime .Q false) (pair_poly c t))
  have p := pair_poly (pair_polytime .P true) (pair_poly (pair_polytime .P false) (pair_poly c q))
  exact pair_poly c (pair_poly (const_poly [false,false]) (pair_poly c p))

theorem lastTags (ps : List (Fin s)) (u : Spine (Var n) (Slots.Item F) s) :
    (run u (arrange ps [] [])).map question = restTags (ps.length+1) := by
  induction ps generalizing u with
  | nil => rfl
  | cons i ps ih =>
    have eq : arrange (ι:=Var n) (J:=Slots.Item F) (i :: ps) [] [] =
        .pad i :: arrange ps [] [] := by
      cases ps <;> rfl
    rw [eq,RowSchedule.run]
    rw [List.map_append,ih,List.length_cons,restTags,List.replicate_succ,List.flatten_cons]
    rfl

theorem ordinaryTags (ps : List (Fin s)) (js : List (Slots.Item F)) (enough : js.length ≤ ps.length)
    (u : Spine (Var n) (Slots.Item F) s) :
    (run u (arrange ps [] js)).map question =
      js.flatMap (fun j => itemTags (slot j.val)) ++ restTags (ps.length-js.length+1) := by
  induction js generalizing u ps with
  | nil => exact lastTags ps u
  | cons j js ih =>
    cases ps with
    | nil => simp at enough
    | cons i ps =>
      change (Stage.rows u (.pad i) ++ (Stage.rows (Stage.tip (.pad i)) (.item j) ++
        run (Stage.tip (.item j)) (arrange ps [] js))).map question = _
      rw [List.map_append,List.map_append,ih _ (by simpa using enough),
        List.length_cons,List.length_cons,Nat.succ_sub_succ,List.flatMap_cons]
      rfl

theorem scheduleTags (ps : List (Fin s)) (ls : List (Lit (Var n))) (js : List (Slots.Item F))
    (enough : ls.length + js.length ≤ ps.length) (u : Spine (Var n) (Slots.Item F) s) :
    (run u (arrange ps ls js)).map question =
      ls.flatMap (fun l => block (lit l)) ++
        (js.flatMap (fun j => itemTags (slot j.val)) ++
         restTags (ps.length - (ls.length + js.length) + 1)) := by
  induction ls generalizing ps u with
  | nil => simpa only [List.flatMap_nil,List.nil_append,List.length_nil,Nat.zero_add]
      using ordinaryTags ps js (by simpa using enough) u
  | cons l ls ih =>
    cases ps with
    | nil => simp at enough
    | cons i ps =>
      change (Stage.rows u (.pad i) ++ (Stage.rows (Stage.tip (.pad i)) (.pair l) ++
        run (Stage.tip (.pair l)) (arrange ps ls js))).map question = _
      simp only [List.length_cons] at enough
      rw [List.map_append,List.map_append,ih _ (by omega),List.length_cons,
        List.length_cons,Nat.succ_add,Nat.succ_sub_succ,List.flatMap_cons]
      rfl

def schedule (z : Word) := encodeList seed ++
  (concat pairCode (fun _ => []) labels z ++
    (concat itemCode (fun _ => []) slots z ++
      blockOf (encodeList plain) (fun w => surplus w ++ [true]) z))

theorem schedule_poly : PolyTime schedule :=
  cat_poly (const_poly _) (cat_poly (concat_poly pairCode_poly (const_poly []) labels_poly)
    (cat_poly (concat_poly itemCode_poly (const_poly []) slots_poly)
      (blockOf_polyTime _ _ (cat_poly surplus_poly (const_poly _)))))

theorem schedule_spec (I : Instance n) :
    schedule (NCLWord.encode I) = encodeList ((RowSchedule.rows I.problem).map question) := by
  have hs := (Padded.sizes I.problem).1
  unfold Padded.groupCount at hs
  have enough : I.problem.labels.length + (Slots.items I.problem.cnf).length ≤
      (List.finRange (Padded.s I.problem)).length := by
    rw [List.length_finRange]
    omega
  have lab := labels_spec I
  rw [row] at lab
  rw [schedule,concat_spec _ _ _ _ _ lab,concat_spec _ _ _ _ _ (slots_spec I),
    List.flatMap_map,List.flatMap_map,blockOf_spec,List.length_append,surplus_spec,repeating]
  simp only [pairCode,itemCode,secondWord_pair]
  rw [flat_encode,flat_encode]
  simp only [←encodeList_append,RowSchedule.rows,List.map_cons,RowSchedule.steps,
    scheduleTags _ _ _ enough,List.length_finRange,Padded.groupCount]
  rfl

end Bridge.Integral.Adjust
