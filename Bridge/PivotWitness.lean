import Bridge.PivotGate

namespace Bridge.Pivot.Scan
open Complexity SingleCut ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (encodeList)
open SectionG.EdgeLabelSort (edgeVal)
open BinaryTarget (Data edgeLabels faceLabels)
set_option maxHeartbeats 220000

def attempt (r : Bool) (z : Word) : Word :=
  if check r (pairWords (firstWord z) (firstWord (secondWord z))) ||
      check r (pairWords (firstWord z) (secondWord (secondWord z))) then [true] else []

def find (r : Bool) := Emit.concat (attempt r) (fun w => w) firstWord

def gate (r : Bool) (rule : Rule) : FilterSearch.Gate := fun bits x y =>
  Execution.gate rule bits x y &&
    !decide (find r (pairWords (edgeWords bits) (pairWords (hinges x) (hinges y))) = [])

theorem attempt_poly (r : Bool) : PolyTime (attempt r) := by
  have left := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  have right := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
  have a := polyTime_comp (g:=fun w => [check r w]) (check_poly r)
    (pair_poly firstWord_polyTime left)
  have b := polyTime_comp (g:=fun w => [check r w]) (check_poly r)
    (pair_poly firstWord_polyTime right)
  refine polyTime_congr (fun z => ?_)
    (cond_poly (bool_poly (· || ·) a b) (const_poly [true]) (const_poly []))
  simp [attempt]

theorem find_poly (r : Bool) : PolyTime (find r) :=
  concat_poly (attempt_poly r) polyTime_id firstWord_polyTime

theorem fast (r : Bool) (rule : Rule) : FilterSearch.Fast (gate r rule) := by
  intro a b ha hb
  have es := polyTime_comp (g:=edgeWords) edgeWords_poly GateAdvance.mesh_poly
  have scan := polyTime_comp (g:=find r) (find_poly r) (pair_poly es (pair_poly ha hb))
  unfold GateAdvance.Flag
  refine polyTime_congr (fun z => ?_)
    (bool_poly (fun x y => x && !y) (GateAdvance.Mask.gate rule ha hb) (eq_poly scan (const_poly [])))
  simp [gate]

variable {m : Nat} {d : Data} {ws : List Word}
  (labels : ws.map edgeVal = edgeLabels (faceLabels d)) (len : ws.length = m)
  {x y : Masks.Mask m} {a b : Word}
  (hx : ∀ i : Fin m, a[i.val]? = some (!(x i))) (hy : ∀ i : Fin m, b[i.val]? = some (!(y i)))

private theorem tried (z e : Word) (r : Bool) :
    attempt r (pairWords z e) ≠ [] ↔
      check r (pairWords z (firstWord e)) = true ∨
      check r (pairWords z (secondWord e)) = true := by
  simp [attempt]
  grind

include labels len hx hy in
theorem find_spec (r : Bool) :
    find r (input ws a b) ≠ [] ↔
      ∃ v i j, i ≠ j ∧ Leaf.Sole (eligible r d) v x i ∧ Leaf.Sole (eligible r d) v y j := by
  have eq : firstWord (input ws a b) = encodeList ws := firstWord_pair ..
  rw [find,concat_spec _ _ _ _ ws eq]
  simp only [Ne, List.flatMap_eq_nil_iff, Classical.not_forall, tried,
    check_spec labels len hx hy]
  constructor
  · rintro ⟨e,_,hit⟩
    rcases hit with p|p
    · exact ⟨_,p⟩
    · exact ⟨_,p⟩
  · rintro ⟨v,i,j,ne,h,g⟩
    have inc : actual d v i := ((h i).mpr rfl).1.2
    have lt : i.val < ws.length := len.symm ▸ i.isLt
    refine ⟨ws[i.val],List.getElem_mem lt,?_⟩
    simp only [actual,← labels,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some, edgeVal] at inc
    rcases inc with rfl|rfl
    · exact .inl ⟨i,j,ne,h,g⟩
    · exact .inr ⟨i,j,ne,h,g⟩

end Bridge.Pivot.Scan
