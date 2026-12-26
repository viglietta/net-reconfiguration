import Bridge.EmitSlots

namespace Bridge.Emit
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList nthWord nthWord_polyTime)
variable {n : Nat}

def assignment (I : Instance n) (t : Bool) := pack I.start t t

def selected (t : Bool) (z : Word) : Bool :=
  let l := secondWord z
  let key := l.tail
  let x := if key.headD false then t else
    ((firstWord (firstWord z)).drop key.tail.length).headD false
  x == l.headD false

theorem selected_poly (t : Bool) : PolyTime (fun z => [selected t z]) := by
  have hk := tail_poly secondWord_polyTime
  have test := cond_poly hk (const_poly [t])
    (head_poly (drop_poly (polyTime_comp firstWord_polyTime firstWord_polyTime)
      (tail_poly hk)))
  refine polyTime_congr (fun z => ?_) (bool_poly (· == ·) test secondWord_polyTime)
  unfold selected
  dsimp only
  cases (secondWord z).tail.headD false <;> rfl

theorem selected_spec (I : Instance n) (t : Bool) (l : Lit (Var n)) :
    selected t (pairWords (NCLWord.encode I) (lit l)) = decide (assignment I t l.1 = l.2) := by
  rcases l with ⟨i | b,a⟩
  · rw [Bool.eq_iff_iff,decide_eq_true_eq]
    simp only [selected,secondWord_pair,firstWord_pair,first_spec,lit,key,List.tail_cons,
      List.headD_cons,Bool.false_eq_true,ite_false,drop_head,assignment,pack,beq_iff_eq]
  · cases b <;> cases t <;> cases a <;> simp [selected,lit,key,assignment,pack]

def miss (t : Bool) (w : Word) : Word := if selected t w then [] else [true]

theorem miss_poly (t : Bool) : PolyTime (miss t) :=
  cond_poly (selected_poly t) (const_poly []) (const_poly [true])

def misses (t : Bool) (w : Word) : Word := tally (miss t) w

theorem misses_poly (t : Bool) : PolyTime (misses t) := tally_poly (miss_poly t)

theorem misses_spec (I : Instance n) (t : Bool) (C : Clause (Var n))
    [DecidablePred (fun l : Lit (Var n) => assignment I t l.1 = l.2)] :
    misses t (pairWords (NCLWord.encode I) (row C)) =
      ones (C.length - Digits.count (fun l => assignment I t l.1 = l.2) C) := by
  rw [misses,row,tally_spec,List.flatMap_map]
  induction C with
  | nil => rfl
  | cons l C ih =>
    have le := Digits.count_le (fun x => assignment I t x.1 = x.2) C
    rw [List.flatMap_cons,ih,List.length_cons]
    by_cases q : assignment I t l.1 = l.2
    · simp [miss,selected_spec,q,Digits.count]
    · rw [show miss t (pairWords (NCLWord.encode I) (lit l)) = [true] by
          simp [miss,selected_spec,q]]
      have h : Digits.count (fun x => assignment I t x.1 = x.2) (l :: C) =
          Digits.count (fun x => assignment I t x.1 = x.2) C := by simp [Digits.count,q]
      rw [h,Nat.succ_sub le]
      simp [ones,List.replicate_succ]

theorem prefix_spec (ss : List Nat) (i j : Nat) :
    Slots.prefixRaw ss (i,j) = decide (j < ss.getD i 0) := by
  induction ss generalizing i with
  | nil => simp [Slots.prefixRaw,List.getD_eq_getElem?_getD]
  | cons s ss ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem head_ones_drop (i j : Nat) :
    ((ones i).drop (ones j).length).headD false = decide (j < i) := by
  simp only [ones_length,List.headD_eq_head?_getD,List.head?_drop]
  by_cases e : j < i
  · simp [ones,e]
  · simp [ones,e]

def slotBit (t : Bool) (z : Word) : Bool :=
  let w := firstWord z
  let p := secondWord z
  let c := nthWord (pairWords (cnf w) (firstWord p))
  ((misses t (pairWords w c)).drop (secondWord p).length).headD false

theorem slotBit_poly (t : Bool) : PolyTime (fun z => [slotBit t z]) := by
  have c := polyTime_comp (g:=nthWord) nthWord_polyTime
    (pair_poly (polyTime_comp (g:=cnf) cnf_poly firstWord_polyTime)
      (polyTime_comp firstWord_polyTime secondWord_polyTime))
  have k := polyTime_comp (g:=misses t) (misses_poly t) (pair_poly firstWord_polyTime c)
  exact head_poly (drop_poly k (polyTime_comp secondWord_polyTime secondWord_polyTime))

theorem slack_get {ι : Type} (P : Lit ι → Prop) [DecidablePred P] (F : CNF ι) (i : Nat) :
    (Digits.slackFor P F).getD i 0 =
      (F.getD i []).length - Digits.count P (F.getD i []) := by
  simp only [Digits.slackFor,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases F[i]? <;> rfl

theorem slotBit_spec (I : Instance n) (t : Bool) (j : Slots.Item I.problem.cnf) :
    slotBit t (pairWords (NCLWord.encode I) (slot j.val)) =
      I.problem.switches (assignment I t) j := by
  simp only [slotBit,slot,firstWord_pair,secondWord_pair,cnf_spec,get_row,misses_spec,
    head_ones_drop,Problem.switches,Slots.prefixBits]
  rw [prefix_spec _ j.val.1 j.val.2,slack_get]

end Bridge.Emit
