import RecordDecode
import Blooming.ScaleWordRead

namespace NetSpace.Record
open Bloom Search.Binary Search.Binary.Gen
open Complexity (pairWords)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredIteration (iter)
set_option maxHeartbeats 140000
set_option maxRecDepth 6000
open Bloom.Plan.EmitPlane (number_time)
variable {A : Type} {w f : A → Word} {n e : A → Nat}

theorem scalar_time (h : Fast w f) : Fast w (fun x => Target.scalar (scalar (f x)).1) :=
  (Dilate.read_q h).print

theorem point_time (h : Fast w f) : Fast w (fun x => Target.point (readPoint (f x))) :=
  ((scalar_time h).cat (scalar_time h.after)).cat (scalar_time h.after.after)

theorem triple_time (h : Fast w f) :
    Fast w (fun x => triple (readMany scalar 3 (f x)).1) := by
  apply (point_time h).change
  intro x
  simp only [triple,List.finRange_succ,List.finRange_zero,List.flatMap_cons,List.flatMap_nil,
    List.map_nil,List.map_cons,List.append_nil,List.append_assoc,Target.point]
  rfl

private theorem triple_tail (v : Word) :
    (readMany scalar 3 v).2 = (scalar (scalar (scalar v).2).2).2 := by
  rw [remaining]
  simp only [iter]

theorem face_time (h : Fast w f) :
    Fast w (fun x => faceWord (readFace (f x)).1) := by
  apply ((triple_time h).cat (scalar_time h.after.after.after)).change
  intro x
  simp only [faceWord,readFace,triple_tail]

theorem table_time (h : Fast w f) (l : Len w n) :
    Fast w (fun x => (List.finRange (n x+1)).flatMap
      (fun j => faceWord (planes (n x) (f x) j))) := by
  let m := fun x => n x+1
  have p := (h.lift m).iter face_shrink (idx w m)
  apply (loop (l.add (Len.const 1)) (face_time p)).change
  intro x
  simp only [planes,fetch readFace]
  have t : (fun v => (readFace v).2) = afterFace := by
    funext v
    simp only [readFace,triple_tail,afterFace,more3]
  rw [t]

theorem vertex_time (h : Fast w f) (l : Len w n) :
    Fast w (fun x => (vertices (n x) (f x)).flatMap Target.point) := by
  have p := (h.lift n).skip (idx w n)
  apply (loop l (point_time p)).change
  intro x
  simp only [vertices,List.flatMap_map]

theorem header_time {t : A → Word} (h : Fast w f) (l : Len w n) :
    Fast w (fun x => (meshOf (n x) (e x) (f x) (t x)).header) := by
  have m : Len w (fun x => countV (f x)) := h.numTail.capped h.len
  have b : Fast w (fun x => body (f x)) := h.numTail.numTail
  have size : Len w (fun x => (vertices (countV (f x)) (body (f x))).length) :=
    m.change fun _ => by simp [vertices]
  exact (((number_time l).cat (number_time size)).cat (vertex_time b m)).cat
    (table_time (b.skip m) l)

theorem index_time (h : Fast w f) (l : Len w n) :
    Len w (fun x => (index (n x) (f x)).val) := by
  apply Fast.change (h.take l).len
  intro x
  simp only [index,List.length_take,min_comm]

theorem row_time {t : A → Word} {j : ∀ x, Fin (e x)} (h : Fast w f) (l : Len w n)
    (s : Len w (fun x => (j x).val)) :
    Fast w (fun x => (meshOf (n x) (e x) (t x) (f x)).row (j x)) := by
  have u := (h.iter Mesh.shrink s).call firstWord_polyTime
  have v := u.call secondWord_polyTime
  have q := v.call secondWord_polyTime
  have r := q.call secondWord_polyTime
  exact (index_time (u.call firstWord_polyTime) l).pair
    ((index_time (v.call firstWord_polyTime) l).pair
      ((q.call firstWord_polyTime).len.pair
        ((r.call firstWord_polyTime).len.pair (triple_time (r.call secondWord_polyTime)))))

theorem rows_time {t : A → Word} (h : Fast w f) (l : Len w n) (k : Len w e) :
    Fast w (fun x => (meshOf (n x) (e x) (t x) (f x)).rows) := by
  have v := row_time (n:=fun x : Mark e => n x.1) (e:=fun x => e x.1)
    (j:=fun x => x.2) (t:=fun x => t x.1) (h.lift e) (l.lift e) (idx w e)
  exact loop k (v.pair (Fast.const []))

end NetSpace.Record
