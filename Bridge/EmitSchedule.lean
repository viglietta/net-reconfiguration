import Bridge.EmitPadding
import Bridge.EmitEndpoint
import Bridge.RowSchedule

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (blockOf blockOf_spec blockOf_polyTime encodeList_append)
open RowSchedule (arrange run Stage Spine)
variable {n s : Nat} {F : CNF (Var n)}

def plain : List Word := [[false,true],[false,false],[false,true]]
def seed : List Word := [[false,false],[false,true],[false,true]]

def literalTags (x : Word) : List Word :=
  let a := [true,true,false] ++ x
  let b := [true,false,false] ++ x
  let keep := [false,true]
  plain ++ [a,b,keep,b,a,keep,b,keep,a]

def itemTags (x : Word) : List Word :=
  plain ++ [[true,true,true] ++ x,[true,false,true] ++ x,[false,true]]

def restTags (k : Nat) := (List.replicate k plain).flatten

theorem lastTags (ps : List (Fin s)) (u : Spine (Var n) (Slots.Item F) s) :
    (run u (arrange ps [] [])).map tag = restTags (ps.length+1) := by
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
    (run u (arrange ps [] js)).map tag =
      js.flatMap (fun j => itemTags (slot j.val)) ++ restTags (ps.length-js.length+1) := by
  induction js generalizing u ps with
  | nil => exact lastTags ps u
  | cons j js ih =>
    cases ps with
    | nil => simp at enough
    | cons i ps =>
      change (Stage.rows u (.pad i) ++ (Stage.rows (Stage.tip (.pad i)) (.item j) ++
        run (Stage.tip (.item j)) (arrange ps [] js))).map tag = _
      rw [List.map_append,List.map_append,ih _ (by simpa using enough),
        List.length_cons,List.length_cons,Nat.succ_sub_succ,List.flatMap_cons]
      rfl

theorem scheduleTags (ps : List (Fin s)) (ls : List (Lit (Var n))) (js : List (Slots.Item F))
    (enough : ls.length + js.length ≤ ps.length) (u : Spine (Var n) (Slots.Item F) s) :
    (run u (arrange ps ls js)).map tag =
      ls.flatMap (fun l => literalTags (lit l)) ++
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
        run (Stage.tip (.pair l)) (arrange ps ls js))).map tag = _
      simp only [List.length_cons] at enough
      rw [List.map_append,List.map_append,ih _ (by omega),List.length_cons,
        List.length_cons,Nat.succ_add,Nat.succ_sub_succ,List.flatMap_cons]
      rfl

theorem repeating (k : Nat) :
    (List.replicate k (encodeList plain)).flatten = encodeList (restTags k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,restTags,restTags,
      List.replicate_succ,List.flatten_cons,encodeList_append]

def literalCode (w : Word) := encodeList (literalTags (secondWord w))
def itemCode (w : Word) := encodeList (itemTags (secondWord w))

theorem literalCode_poly : PolyTime literalCode := by
  have a := cat_poly (const_poly [true,true,false]) secondWord_polyTime
  have b := cat_poly (const_poly [true,false,false]) secondWord_polyTime
  have c := const_poly [false,true]
  exact pair_poly c (pair_poly (const_poly [false,false]) (pair_poly c
    (pair_poly a (pair_poly b (pair_poly c (pair_poly b (pair_poly a (pair_poly c
      (pair_poly b (pair_poly c (pair_poly a (const_poly []))))))))))))

theorem itemCode_poly : PolyTime itemCode :=
  pair_poly (const_poly [false,true]) (pair_poly (const_poly [false,false])
    (pair_poly (const_poly [false,true]) (pair_poly
      (cat_poly (const_poly [true,true,true]) secondWord_polyTime)
      (pair_poly (cat_poly (const_poly [true,false,true]) secondWord_polyTime)
        (const_poly (encodeList [[false,true]]))))))

def schedule (z : Word) := encodeList seed ++
  (concat literalCode (fun _ => []) labels z ++
    (concat itemCode (fun _ => []) slots z ++
      blockOf (encodeList plain) (fun w => surplus w ++ [true]) z))

theorem schedule_poly : PolyTime schedule :=
  cat_poly (const_poly _) (cat_poly (concat_poly literalCode_poly (const_poly []) labels_poly)
    (cat_poly (concat_poly itemCode_poly (const_poly []) slots_poly)
      (blockOf_polyTime _ _ (cat_poly surplus_poly (const_poly _)))))

theorem flat_encode {α : Type} (g : α → List Word) (xs : List α) :
    xs.flatMap (fun x => encodeList (g x)) = encodeList (xs.flatMap g) := by
  simpa only [List.map_id] using encode_flat id g xs

theorem schedule_spec (I : Instance n) :
    schedule (NCLWord.encode I) = encodeList ((RowSchedule.rows I.problem).map tag) := by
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
  simp only [literalCode,itemCode,secondWord_pair]
  rw [flat_encode,flat_encode]
  simp only [←encodeList_append,RowSchedule.rows,List.map_cons,RowSchedule.steps,
    scheduleTags _ _ _ enough,List.length_finRange,Padded.groupCount]
  rfl

end Bridge.Emit
