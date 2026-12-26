import MeshData
import Blooming.SearchNumbers

namespace Mesh
open Bloom Bloom.Search Bloom.Search.Binary Bloom.Search.Binary.Gen
open Complexity (pairWords)
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredIteration (iter)

variable {X : Type} {w : X → Word} {n e : X → Nat}
    {a : ∀ x, Data (n x) (e x)}

theorem front {p q : X → Word} (h : Fast w (fun x => pairWords (p x) (q x))) :
    Fast w p := (h.call firstWord_polyTime).change fun _ => firstWord_pair _ _

theorem back {p q : X → Word} (h : Fast w (fun x => pairWords (p x) (q x))) :
    Fast w q := (h.call secondWord_polyTime).change fun _ => secondWord_pair _ _

def skipRow (v : Word) := (secondWord v).take v.length

theorem shrink : Shrink skipRow := by
  refine ⟨(((Fast.self id).call secondWord_polyTime).take (Fast.self id).len).done,
    fun v => ?_⟩
  simp [skipRow]

theorem skipRow_pair (s t : Word) : skipRow (pairWords s t) = t := by
  rw [skipRow,secondWord_pair]
  exact List.take_of_length_le (by simp [pairWords]; omega)

theorem read_row {N : Nat} (f : Fin N → Word) (j : Fin N) :
    firstWord (iter skipRow j.val
      ((List.finRange N).flatMap (fun i => pairWords (f i) []))) = f j := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ k h =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    have add (a b : Word) : pairWords a [] ++ b = pairWords a b := by simp [pairWords]
    rw [add]
    cases j using Fin.cases with
    | zero => exact firstWord_pair _ _
    | succ j =>
      simp only [Fin.val_succ,iter,skipRow_pair]
      exact h (fun i => f i.succ) j

variable (h : Fast w (fun x => (a x).word))
include h

theorem n_time : Len w n := front h

theorem e_time : Len w e := front (back h)

theorem header_time : Fast w (fun x => (a x).header) := front (back (back h))

theorem rows_time : Fast w (fun x => (a x).rows) := back (back (back h))

variable (j : ∀ x, Fin (e x)) (l : Len w (fun x => (j x).val))
include l

theorem row_time : Fast w (fun x => (a x).row (j x)) :=
  (((rows_time h).iter shrink l).call firstWord_polyTime).change fun x =>
    read_row (a x).row (j x)

theorem left_time : Len w (fun x => ((a x).left (j x)).val) := front (row_time h j l)

theorem right_time : Len w (fun x => ((a x).right (j x)).val) :=
  front (back (row_time h j l))

theorem u_time : Len w (fun x => (a x).u (j x)) := front (back (back (row_time h j l)))

theorem v_time : Len w (fun x => (a x).v (j x)) :=
  front (back (back (back (row_time h j l))))

theorem pin_time : Fast w (fun x => triple ((a x).pin (j x))) :=
  back (back (back (back (row_time h j l))))

end Mesh
