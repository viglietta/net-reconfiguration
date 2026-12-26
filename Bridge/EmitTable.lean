import Bridge.EmitKeys
import Bridge.EmitAligned

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps SectionG.EdgeLabelSort TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (encodeList)
open SectionF.SignedRationalField (lessOf lessOf_spec lessOf_polyTime)
open SectionI.Reg (lenW lenW_polyTime lenW_value mapWith_spec)
open SectionI.Reg3 (encodeList_append)
open SectionH.CountingExterior.ExteriorMesh (E0)
open BinaryTarget (EdgeLabel)
variable {n : Nat}

def move (k i : Nat) := if i < 3 then i else i+k

def address (w : Word) :=
  let x := secondWord w
  lenW (if (x.drop 2).headD false then x ++ firstWord w else x)

theorem address_poly : PolyTime address :=
  polyTime_comp (g:=lenW) lenW_polyTime
    (cond_poly (drop_poly secondWord_polyTime (const_poly [true,true]))
      (cat_poly secondWord_polyTime firstWord_polyTime) secondWord_polyTime)

theorem address_spec (ctx : Word) (i : Nat) :
    value (address (pairWords ctx (ones i))) = move ctx.length i := by
  simp only [address,firstWord_pair,secondWord_pair,lenW_value,move]
  have e := head_ones_drop i 2
  rw [ones_length] at e
  rw [e]
  by_cases h : i < 3
  · simp [h,show ¬ 2 < i by omega]
  · simp [h,show 2 < i by omega]

def left (w : Word) := address (pairWords (firstWord w) (firstWord (secondWord w)))
def right (w : Word) := address (pairWords (firstWord w) (secondWord (secondWord w)))

theorem left_poly : PolyTime left :=
  polyTime_comp (g:=address) address_poly
    (pair_poly firstWord_polyTime (polyTime_comp firstWord_polyTime secondWord_polyTime))
theorem right_poly : PolyTime right :=
  polyTime_comp (g:=address) address_poly
    (pair_poly firstWord_polyTime (polyTime_comp secondWord_polyTime secondWord_polyTime))

def numbered (w : Word) : Word :=
  if (lessOf left right w).headD false then pairWords (left w) (right w)
  else pairWords (right w) (left w)

theorem numbered_poly : PolyTime numbered :=
  cond_poly (lessOf_polyTime _ _ left_poly right_poly) (pair_poly left_poly right_poly)
    (pair_poly right_poly left_poly)

theorem numbered_spec (ctx : Word) (e : EdgeLabel) :
    edgeVal (numbered (pairWords ctx (slot e))) = HullRows.side (move ctx.length) e := by
  simp only [numbered,lessOf_spec,left,right,slot,firstWord_pair,secondWord_pair,
    address_spec,List.headD_cons,decide_eq_true_eq,HullRows.side]
  split <;> simp only [edgeVal,firstWord_pair,secondWord_pair,address_spec,Prod.mk.injEq] <;> omega

def outsideKeys := (List.range 2697).map (fun i => slot (E0 i))
def outsideTags := (List.range 2697).map (fun i => [false,SectionI.CanB.e0.getD i false])

def tableKeys (w : Word) :=
  across numbered (fun _ => []) Keys.keys w ++
    across numbered nTotal (fun _ => encodeList outsideKeys) w

def tableTags (w : Word) := schedule w ++ encodeList outsideTags

theorem tableKeys_poly : PolyTime tableKeys :=
  cat_poly (across_poly numbered_poly (const_poly []) Keys.keys_poly)
    (across_poly numbered_poly nTotal_poly (const_poly (encodeList outsideKeys)))

theorem tableTags_poly : PolyTime tableTags := cat_poly schedule_poly (const_poly (encodeList outsideTags))

theorem tableTags_spec (I : Instance n) :
    tableTags (NCLWord.encode I) = encodeList (EmitAligned.tags I) := by
  rw [tableTags,schedule_spec,←encodeList_append]
  rfl

theorem exterior_spec (ctx : Word) (fs : Word) (eq : ctx.length = ColumnFaces.number fs) :
    (outsideKeys.map (fun x => numbered (pairWords ctx x))).map edgeVal =
      (List.range 2697).map (fun i => HullRows.side (RegisteredPatch.fixed fs id) (E0 i)) := by
  simp only [outsideKeys,List.map_map,Function.comp_def,numbered_spec,eq]
  rfl

theorem inner_spec (xs : List EdgeLabel) :
    ((xs.map slot).map (fun x => numbered (pairWords [] x))).map edgeVal =
      xs.map (HullRows.side id) := by
  have e : move 0 = id := by funext i; simp [move]
  simp only [List.map_map,Function.comp_def,numbered_spec,List.length_nil,e]

theorem tableKeys_spec (I : Instance n) :
    ∃ ws : List Word, tableKeys (NCLWord.encode I) = encodeList ws ∧
      ws.map edgeVal = EmitAligned.keys I id := by
  have eq : (nTotal (NCLWord.encode I)).length = ColumnFaces.number (Sequence.flags I.problem) :=
    (nTotal_spec I).trans (Sequence.flags_count I.problem).symm
  rw [tableKeys,across,across,Keys.keys_spec,mapWith_spec,mapWith_spec,←encodeList_append]
  refine ⟨_,rfl,?_⟩
  rw [List.map_append,inner_spec,exterior_spec _ _ eq]

end Bridge.Emit
