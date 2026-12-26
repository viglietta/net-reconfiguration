import Bridge.EmitSlots
import ConvexUnfolding.Nets.Registered.SSAEval
import ConvexUnfolding.Machines.Verifier.EdgeLabelSort
import ConvexUnfolding.Machines.Verifier.HullPipeline

namespace Bridge.Emit
open Complexity ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps SectionG.EdgeLabelSort SectionG.HullPipeline
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg4 (zipW zipW_polyTime zipW_spec pairPr)
open SectionI.Reg3 (encodeList_append)
open BinaryTarget (EdgeLabel)

def edgeWords (bits : Word) := edgeLabelsWord (triplesFromBits bits)

theorem edgeWords_poly : PolyTime edgeWords :=
  polyTime_comp (g:=edgeLabelsWord) edgeLabelsWord_polyTime triplesFromBits_polyTime

theorem edgeWords_spec {bits : Word} {d : BinaryTarget.Data}
    (parsed : BinaryTarget.parse bits = some d) :
    ∃ ws : List Word, edgeWords bits = encodeList ws ∧
      ws.map edgeVal = BinaryTarget.edgeLabels (BinaryTarget.faceLabels d) := by
  obtain ⟨ts,ht,htv⟩ := triplesFromBits_parsed _ _ parsed
  obtain ⟨ws,hw,hwv⟩ := edgeLabelsWord_spec ts
  change ts.map facetVal = BinaryTarget.faceLabels d at htv
  exact ⟨ws,by rw [edgeWords,ht,hw],by rw [hwv,htv]⟩

def entry (w : Word) : Word :=
  if (edgeEqW (pairWords (firstWord w) (firstWord (secondWord w)))).headD false
    then encodeList [secondWord (secondWord w)] else []

theorem entry_poly : PolyTime entry :=
  cond_poly (polyTime_comp (g:=edgeEqW) edgeEqW_polyTime
    (pair_poly firstWord_polyTime (polyTime_comp firstWord_polyTime secondWord_polyTime)))
    (pair_poly (polyTime_comp secondWord_polyTime secondWord_polyTime) (const_poly []))
    (const_poly [])

def findTag := concat entry secondWord firstWord

theorem findTag_poly : PolyTime findTag :=
  concat_poly entry_poly secondWord_polyTime firstWord_polyTime

def takeMatch (k : EdgeLabel) (x : EdgeLabel × Word) : List Word :=
  if k = x.1 then [x.2] else []

theorem entry_spec (w : Word) (p : Word × Word) :
    entry (pairWords w (pairPr p)) = encodeList (takeMatch (edgeVal w) (edgeVal p.1,p.2)) := by
  simp only [entry,pairPr,firstWord_pair,secondWord_pair,edgeEqW_pair,
    List.headD_cons,decide_eq_true_eq,takeMatch]
  split <;> rfl

theorem findTag_spec (w : Word) (ks ts : List Word) :
    findTag (pairWords (zipW (pairWords (encodeList ks) (encodeList ts))) w) =
      encodeList (((ks.map edgeVal).zip ts).flatMap (takeMatch (edgeVal w))) := by
  rw [findTag,zipW_spec,concat_spec _ _ _ _ _ (firstWord_pair ..),secondWord_pair,
    List.flatMap_map,List.zip_map_left,List.flatMap_map]
  induction ks.zip ts with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.flatMap_cons,encodeList_append,entry_spec,ih]
    rfl

theorem missing (k : EdgeLabel) (xs : List (EdgeLabel × Word))
    (no : k ∉ xs.map Prod.fst) : xs.flatMap (takeMatch k) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at no
    rw [List.flatMap_cons,ih no.2]
    simp [takeMatch,no.1]

theorem unique (k : EdgeLabel) (t : Word) (xs : List (EdgeLabel × Word))
    (nd : (xs.map Prod.fst).Nodup) (hit : (k,t) ∈ xs) : xs.flatMap (takeMatch k) = [t] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hit with rfl|inTail
    · rw [missing _ _ no]
      simp [takeMatch]
    · have ne : k ≠ x.1 := fun eq => no (eq ▸ List.mem_map_of_mem (f:=Prod.fst) inTail)
      rw [ih tail inTail]
      simp [takeMatch,ne]

theorem collect (ws out : List Word) (f : Word → Word) (len : ws.length = out.length)
    (ok : ∀ w t, (w,t) ∈ ws.zip out → f w = encodeList [t]) :
    ws.flatMap f = encodeList out := by
  induction ws generalizing out with
  | nil => cases out <;> simp_all [encodeList]
  | cons w ws ih =>
    cases out with
    | nil => simp at len
    | cons t out =>
      rw [List.zip_cons_cons] at ok
      rw [List.flatMap_cons,ok w t (by simp),
        ih _ (by simpa using len) (fun w t h => ok _ _ (List.mem_cons_of_mem _ h))]
      exact (encodeList_append [t] out).symm

def reorder (ks ts physical : Word → Word) := concat findTag
  (fun z => zipW (pairWords (ks z) (ts z))) physical

theorem reorder_poly {ks ts physical : Word → Word}
    (hk : PolyTime ks) (ht : PolyTime ts) (hp : PolyTime physical) :
    PolyTime (reorder ks ts physical) :=
  concat_poly findTag_poly (polyTime_comp (g:=zipW) zipW_polyTime (pair_poly hk ht)) hp

theorem reorder_spec {ks ts physical : Word → Word} {z : Word} {keys tags ws out : List Word}
    (hk : ks z = encodeList keys) (ht : ts z = encodeList tags) (hp : physical z = encodeList ws)
    (nd : (ws.map edgeVal).Nodup) (len : ws.length = out.length)
    (perm : ((ws.map edgeVal).zip out).Perm ((keys.map edgeVal).zip tags)) :
    reorder ks ts physical z = encodeList out := by
  rw [reorder,concat_spec _ _ _ _ _ hp,hk,ht]
  apply collect ws out _ len
  intro w t hit
  rw [findTag_spec]
  have nd' : (((ws.map edgeVal).zip out).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by simp [len])]
    exact nd
  have hit' : (edgeVal w,t) ∈ (ws.map edgeVal).zip out := by
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨_,hit,rfl⟩
  have same := perm.symm.flatMap_right (takeMatch (edgeVal w))
  rw [unique _ _ _ nd' hit'] at same
  rw [same.eq_singleton]

end Bridge.Emit
