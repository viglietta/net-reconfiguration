import Bridge.EmitWindow

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

open RationalArea (Q3)
open SectionI.Reg (rangeW rangeW_polyTime)
open SectionI.Reg3 (encodeList_append)
open Chain.Patch (mark window source point)
open Padded (Point)

def setup (p q u xs fs : Word) :=
  pairWords (pairWords p (pairWords q u)) (pairWords xs fs)

def columnEntry (w : Word) :=
  let dat := firstWord (firstWord w)
  let seq := secondWord (firstWord w)
  let i := secondWord w
  chunk (firstWord dat) (firstWord (secondWord dat)) (secondWord (secondWord dat))
    (dropWord (pairWords (firstWord seq) i)) ((secondWord seq).drop i.length)

theorem columnEntry_poly : PolyTime columnEntry := by
  have dat := polyTime_comp firstWord_polyTime firstWord_polyTime
  have seq := polyTime_comp secondWord_polyTime firstWord_polyTime
  have qu := polyTime_comp secondWord_polyTime dat
  exact chunk_poly (polyTime_comp firstWord_polyTime dat) (polyTime_comp firstWord_polyTime qu)
    (polyTime_comp secondWord_polyTime qu) (polyTime_comp (g:=dropWord) dropWord_polyTime
      (pair_poly (polyTime_comp firstWord_polyTime seq) secondWord_polyTime))
    (drop_poly (polyTime_comp secondWord_polyTime seq) secondWord_polyTime)

theorem columnEntry_spec {ι : Type} (d : Problem ι) (p q : Word) {b : Nat}
    (fine : Chain.Precision d p.length q.length b)
    (pre : List (Point d)) (v : Point d) (post : List (Point d))
    (e : Chain.column d = pre ++ v::post) :
    columnEntry (pairWords (setup p q (ratWord (Chain.unit d)) (samples (Chain.Patch.line d p.length q.length))
      (false::Sequence.flags d)) (ones pre.length)) =
    points ((Chain.Patch.emit d v).map (point d p.length q.length)) := by
  have fs : (false::Sequence.flags d).drop pre.length = mark d v::post.map (mark d) := by
    rw [← (Chain.Patch.schedule d).1,e,List.map_append,List.map_cons,
      ← List.length_map (f:=mark d) (as:=pre),List.drop_left]
  have h := chunk_spec d p q fine v (by rw [e]; simp) (post.map (mark d))
  rw [window,Chain.Patch.idx d pre post v e] at h
  simp only [columnEntry,setup,firstWord_pair,secondWord_pair,drop_samples,ones_length,fs]
  exact h

theorem concat_ordered {X : Type} (a : X → List X) (b : X → Q3)
    (xs : List X) (g : Nat → Word)
    (h : ∀ pre v post, xs = pre ++ v::post → g pre.length = points ((a v).map b)) :
    (List.range xs.length).flatMap g = points ((xs.flatMap a).map b) := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun i => g (i+1)) (by
      intro pre v post e
      exact h (x::pre) v post (by rw [List.cons_append,e]))
    have head : g 0 = points ((a x).map b) := h [] x xs rfl
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,head,
      List.flatMap_cons,List.map_append]
    simp only [tail,points,List.map_append,encodeList_append] at tail ⊢

variable {n : Nat} {p q : Word → Word}

def stage (p q : Word → Word) (w : Word) :=
  setup (p w) (q w) (unit w) (line p q w) ([false] ++ flags w)

def indicesOfColumn (w : Word) := rangeW (ones ([false] ++ flags w).length)

def insertion (p q : Word → Word) := concat columnEntry (stage p q) indicesOfColumn

theorem stage_poly (hp : PolyTime p) (hq : PolyTime q) : PolyTime (stage p q) :=
  pair_poly (pair_poly hp (pair_poly hq unit_poly))
    (pair_poly (line_poly hp hq) (cat_poly (const_poly [false]) flags_poly))

theorem indicesOfColumn_poly : PolyTime indicesOfColumn :=
  polyTime_comp (g:=rangeW) rangeW_polyTime
    (repeat_poly true (cat_poly (const_poly [false]) flags_poly))

theorem insertion_poly (hp : PolyTime p) (hq : PolyTime q) : PolyTime (insertion p q) :=
  concat_poly columnEntry_poly (stage_poly hp hq) indicesOfColumn_poly

theorem insertion_spec (I : Instance n) (p q : Word → Word) {b : Nat}
    (fine : Chain.Precision I.problem (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length b) :
    insertion p q (NCLWord.encode I) =
      points ((Sequence.order I.problem).map (point I.problem
        (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length)) := by
  have ix : indicesOfColumn (NCLWord.encode I) =
      encodeList ((List.range (Chain.column I.problem).length).map ones) := by
    rw [indicesOfColumn,flags_spec,List.singleton_append,← (Chain.Patch.schedule I.problem).1,
      List.length_map,range_spec]
  rw [insertion,concat_spec _ _ _ _ _ ix,List.flatMap_map,stage,flags_spec,List.singleton_append,unit_spec,
    line_spec I p q fine,← (Chain.Patch.schedule I.problem).2]
  exact concat_ordered _ _ _ _ (columnEntry_spec I.problem _ _ fine)

end Bridge.Emit
