import Bridge.EmitPadding
import Bridge.InsertedEdges

namespace Bridge.Emit.Keys
open Complexity SingleCut ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (rangeW rangeW_polyTime)
open SectionI.Reg3 (encodeList_append)
open InsertedEdges (Edge series block)

def state (xs : Word) (prev : Bool) (k : Nat) := pairWords xs (prev :: ones k)

def next (w : Word) : Word :=
  let xs := firstWord w
  let old := (secondWord w).tail
  let b := xs.headD false
  pairWords xs.tail ([b] ++ ((if b then [true,true] else [true]) ++ old))

theorem next_poly : PolyTime next :=
  pair_poly (tail_poly firstWord_polyTime) (cat_poly (head_poly firstWord_polyTime)
    (cat_poly (cond_poly firstWord_polyTime (const_poly _) (const_poly _))
      (tail_poly secondWord_polyTime)))

theorem step_size (w : Word) : (next w).length ≤ w.length + 4 := by
  have h : 2*(firstWord w).length + (secondWord w).length ≤ w.length := by
    cases e : StackPair.decodePair w with
    | none => simp [(projections_malformed _ e).1,(projections_malformed _ e).2]
    | some p =>
      rcases p with ⟨a,b⟩
      rw [(StackPair.decodePair_eq_some_iff _ _ _).mp e,firstWord_pair,secondWord_pair,
        Complexity.pairWords_length]
      omega
  unfold next
  dsimp only
  split <;> simp only [Complexity.pairWords_length,List.length_tail,List.length_cons,
    List.length_nil,List.length_append] <;> omega

theorem step (xs : Word) (b prev : Bool) (k : Nat) :
    next (state (b :: xs) prev k) = state xs b (if b then k+2 else k+1) := by
  cases b <;> simp [state,next,ones,List.replicate_succ]

def old (prev : Bool) (k : Nat) := if prev then k-2 else k-1

def spine (w : Word) : Word :=
  if (secondWord w).headD false then (secondWord w).tail.tail.tail else (secondWord w).tail.tail

theorem spine_poly : PolyTime spine :=
  cond_poly secondWord_polyTime (tail_poly (tail_poly (tail_poly secondWord_polyTime)))
    (tail_poly (tail_poly secondWord_polyTime))

theorem spine_spec (xs : Word) (prev : Bool) (k : Nat) :
    spine (state xs prev k) = ones (old prev k) := by
  have h (j : Nat) : (ones j).tail = ones (j-1) := by
    cases j <;> simp [ones,List.replicate_succ]
  cases prev <;> simp [spine,state,old,h,Nat.sub_sub]

def triple (a b c k : Word) : Word := encodeList [pairWords a k,pairWords b k,pairWords c k]

theorem triple_poly {a b c k : Word → Word} (ha : PolyTime a) (hb : PolyTime b)
    (hc : PolyTime c) (hk : PolyTime k) :
    PolyTime (fun z => triple (a z) (b z) (c z) (k z)) :=
  pair_poly (pair_poly ha hk) (pair_poly (pair_poly hb hk)
    (pair_poly (pair_poly hc hk) (const_poly [])))

def read (w : Word) : Word :=
  let k := (secondWord w).tail
  triple [] [true] (spine w) k ++
    if (firstWord w).headD false then triple (spine w) [] k (true :: k) else []

theorem read_poly : PolyTime read := by
  have hk := tail_poly secondWord_polyTime
  exact cat_poly (triple_poly (const_poly []) (const_poly [true]) spine_poly hk)
    (cond_poly firstWord_polyTime (triple_poly spine_poly (const_poly []) hk
      (cat_poly (const_poly [true]) hk)) (const_poly []))

theorem read_spec (xs : Word) (b prev : Bool) (k : Nat) :
    read (state (b :: xs) prev k) =
      encodeList ((block (old prev k) k b).map slot) := by
  rw [read]
  rw [spine_spec,state,firstWord_pair,secondWord_pair,block,List.map_append,encodeList_append]
  cases b <;> rfl

def atStep (w : Word) := read (iterateWord next w)

theorem atStep_poly : PolyTime atStep :=
  polyTime_comp (g:=read) read_poly (iterateWord_polyTime_of_additive _ next_poly 4 step_size)

theorem read_all (xs : Word) (prev : Bool) (k : Nat) (large : 3 ≤ k) :
    (List.range xs.length).flatMap
      (fun i => atStep (pairWords (state xs prev k) (ones i))) =
      encodeList ((series (old prev k) k xs).map slot) := by
  induction xs generalizing prev k with
  | nil => rfl
  | cons b xs ih =>
    have h := ih b (if b then k+2 else k+1) (by split <;> omega)
    rw [show old b (if b then k+2 else k+1) = k by cases b <;> simp [old]] at h
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      series,List.map_append,encodeList_append]
    simp only [atStep,iterateWord_pair,ones_length,iter_zero,iter_succ,step,read_spec] at h ⊢
    rw [h]

def initial (w : Word) := state (flags w) false 4
def positions (w : Word) := rangeW (ones (flags w).length)
def keys (w : Word) :=
  encodeList ((InsertedEdges.triple 0 1 2 3).map slot) ++ concat atStep initial positions w

theorem initial_poly : PolyTime initial := pair_poly flags_poly (const_poly _)
theorem positions_poly : PolyTime positions :=
  polyTime_comp (g:=rangeW) rangeW_polyTime (repeat_poly true flags_poly)
theorem keys_poly : PolyTime keys :=
  cat_poly (const_poly _) (concat_poly atStep_poly initial_poly positions_poly)

theorem keys_spec {n : Nat} (I : Instance n) :
    keys (NCLWord.encode I) = encodeList ((InsertedEdges.edges (Sequence.flags I.problem)).map slot) := by
  have eq (w : Word) : positions w = encodeList ((List.range (flags w).length).map ones) :=
    range_spec _
  rw [keys,concat_spec _ _ _ _ _ (eq _),List.flatMap_map,initial,flags_spec,read_all _ _ _ (by decide),
    InsertedEdges.edges,List.map_append,encodeList_append]
  rfl

end Bridge.Emit.Keys
