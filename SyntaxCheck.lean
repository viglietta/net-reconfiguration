import RecordFields

namespace NetSpace.Record
open Bloom Search.Binary Search.Binary.Gen
open Complexity (pairWords)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredIteration (iter)
set_option maxHeartbeats 520000
set_option maxRecDepth 6000
variable {A : Type} {w nw ew h t a b : A → Word} {n : A → Nat}

private theorem mask_eq (v : Word) (k : Nat) :
    (List.finRange k).flatMap (fun i => [(v.drop i.val).headD false]) =
      Bridge.hinges (Bridge.Binary.cuts k v) := by
  simp only [Bridge.hinges,Bridge.Binary.cuts,Bool.not_not,List.ofFn_eq_map,
    List.getD_eq_getElem?_getD,List.headD_eq_head?_getD,List.head?_drop]
  induction List.finRange k with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,List.map_cons,ih,List.singleton_append]

theorem mask_time (r : Fast w a) (l : Len w n) :
    Fast w (fun x => Bridge.hinges (Bridge.Binary.cuts (n x) (a x))) := by
  refine (loop l (((r.lift n).drop (idx w n)).sign)).change ?_
  exact fun x => mask_eq (a x) (n x)

theorem assemble_time (r : Fast w nw) (s : Fast w ew) (p : Fast w h) (q : Fast w t)
    (u : Fast w a) (v : Fast w b) :
    Fast w (fun x => (assemble (nw x) (ew x) (h x) (t x) (a x) (b x)).word) := by
  have hdr := header_time (t:=t) (e:=fun x => (ew x).length) p r.len
  have rows := rows_time (t:=h) q r.len s.len
  exact (r.len.pair (s.len.pair (hdr.pair rows))).pair
    ((mask_time u s.len).pair (mask_time v s.len))

theorem reencode : Fast id (fun w : Word => (parse w).word) := by
  have x := Fast.self (id : Word → Word)
  have m := x.call firstWord_polyTime
  have p := x.call secondWord_polyTime
  have e := m.call secondWord_polyTime
  have d := e.call secondWord_polyTime
  exact assemble_time (m.call firstWord_polyTime) (e.call firstWord_polyTime)
    (d.call firstWord_polyTime) (d.call secondWord_polyTime)
    (p.call firstWord_polyTime) (p.call secondWord_polyTime)

theorem canonical (w : Word) : (parse w).word = w ↔ ∃ x : Record, x.word = w := by
  constructor
  · exact fun h => ⟨parse w,h⟩
  · rintro ⟨x,rfl⟩
    rw [parse_word]

end NetSpace.Record

namespace NetSpace
open Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn

theorem syntax_check : Can id (fun w => ∃ x : Record, x.word = w) := by
  apply (Can.bit (Record.reencode.eq (Fast.self id))).change
  intro w
  exact decide_eq_true_iff.trans (Record.canonical w)

end NetSpace
