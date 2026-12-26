import Bridge.PivotPhysical
import Bridge.EmitPermute

namespace Bridge.Pivot.Scan
open Complexity SingleCut ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (encodeList nthWord nthWord_polyTime nthWord_spec)
open SectionG.EdgeLabelSort (edgeVal eqLab eqLab_pair eqLab_polyTime)
open SectionI.Reg (rangeW rangeW_polyTime)
open BinaryTarget (Data edgeLabels faceLabels)
set_option maxHeartbeats 130000

abbrev Pick := Bool → Bool → Bool
def input (ws : List Word) (x y : Word) := pairWords (encodeList ws) (pairWords x y)
def chosen (f : Pick) (z : Word) : Word :=
  let h := firstWord (firstWord z)
  let v := secondWord (firstWord z)
  let i := secondWord z
  let e := nthWord (pairWords (firstWord h) i)
  let l := eqLab (pairWords (firstWord e) v)
  let r := eqLab (pairWords (secondWord e) v)
  let a := (firstWord (secondWord h)).drop i.length
  let b := (secondWord (secondWord h)).drop i.length
  if (l.headD false || r.headD false) && f (!a.headD false) (!b.headD false) then [true] else []

theorem chosen_poly (f : Pick) : PolyTime (chosen f) := by
  have h := polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime
  have v := polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime
  have e := polyTime_comp (g:=nthWord) nthWord_polyTime (pair_poly (polyTime_comp (g:=firstWord) firstWord_polyTime h) secondWord_polyTime)
  have l := polyTime_comp (g:=eqLab) eqLab_polyTime (pair_poly (polyTime_comp (g:=firstWord) firstWord_polyTime e) v)
  have r := polyTime_comp (g:=eqLab) eqLab_polyTime (pair_poly (polyTime_comp (g:=secondWord) secondWord_polyTime e) v)
  have a := drop_poly (polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime h)) secondWord_polyTime
  have b := drop_poly (polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime h)) secondWord_polyTime
  have h0 := cond_poly (bool_poly (· && ·) (bool_poly (· || ·) l r)
    (bool_poly (fun x y => f (!x) (!y)) a b)) (const_poly [true]) (const_poly [])
  refine polyTime_congr (fun z => ?_) h0
  simp [chosen]

def collect (f : Pick) := Emit.concat (chosen f) (fun z => z)
  (fun z => rangeW (Emit.size (firstWord (firstWord z))))

theorem collect_poly (f : Pick) : PolyTime (collect f) := by
  have h0 := concat_poly (chosen_poly f) polyTime_id
    (polyTime_comp (g:=rangeW) rangeW_polyTime (polyTime_comp (g:=Emit.size) size_poly (polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime)))
  exact h0

variable {m : Nat} {d : Data} {ws : List Word}
  (labels : ws.map edgeVal = edgeLabels (faceLabels d)) (len : ws.length = m)
  {x y : Masks.Mask m} {a b : Word}
  (hx : ∀ i : Fin m, a[i.val]? = some (!(x i))) (hy : ∀ i : Fin m, b[i.val]? = some (!(y i)))

def incident (raw : Data) (v : Nat) (i : Fin m) : Bool :=
  let k := (edgeLabels (faceLabels raw)).getD i.val (0,0)
  decide (k.1 = v ∨ k.2 = v)

theorem incidence (raw : Data) (v : Nat) (i : Fin m) :
    incident raw v i = true ↔ actual raw v i := by simp [incident,actual]

def hits (f : Pick) (raw : Data) (v : Nat) (x y : Masks.Mask m) :=
  (List.finRange m).filter fun i => incident raw v i && f (x i) (y i)

include labels len hx hy in
private theorem chosen_spec (v : Word) (f : Pick) (i : Fin m) :
    chosen f (pairWords (pairWords (input ws a b) v) (ones i.val)) =
      if incident d (value v) i && f (x i) (y i) then [true] else [] := by
  have lt : i.val < ws.length := len.symm ▸ i.isLt
  have eq : (edgeLabels (faceLabels d)).getD i.val (0,0) = edgeVal (ws.getD i.val []) := by
    rw [← labels,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
    rfl
  simp only [chosen,input,firstWord_pair,secondWord_pair,nthWord_spec,ones_length,
    eqLab_pair,List.head?_cons,List.headD_eq_head?_getD,List.head?_drop,hx,hy,
    Option.getD_some,Bool.not_not,incident,eq,edgeVal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]

private theorem tally {α : Type} (p : α → Bool) (xs : List α) :
    xs.flatMap (fun i => if p i then [true] else []) = ones (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    cases p i <;> simp [ones,List.replicate_succ]

include labels len hx hy in
theorem collect_spec (v : Word) (f : Pick) :
    collect f (pairWords (input ws a b) v) =
      ones (hits f d (value v) x y).length := by
  have eq : rangeW (Emit.size (firstWord (firstWord (pairWords (input ws a b) v)))) =
      encodeList (((List.finRange m).map Fin.val).map ones) := by
    rw [firstWord_pair,input,firstWord_pair,size_spec,len,range_spec,range_fin]
  rw [collect,concat_spec _ _ (fun z => rangeW (Emit.size (firstWord (firstWord z)))) (pairWords (input ws a b) v) _ eq,List.flatMap_map,List.flatMap_map,hits,← tally]
  simp only [chosen_spec labels len hx hy]

end Bridge.Pivot.Scan
