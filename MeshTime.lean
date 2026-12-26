import MeshDepth
import Blooming.EmitPlaneField

namespace Mesh
open Bloom Bloom.Search Bloom.Search.Binary Bloom.Search.Binary.Gen
open NetSpace (picks picks_fast eqNat joinB)
open ConvexUnfolding.SectionI.Reg (rep)
set_option maxHeartbeats 1500000

variable {X : Type} {w : X → Word} {n e : X → Nat}
    {a : ∀ x, Data (n x) (e x)} {b : ∀ x, Grid (n x)}
    {cut : ∀ x, Fin (e x) → Bool}

theorem less_time {j k : X → Nat} (hj : Len w j) (hk : Len w k) :
    Bit w (fun x => decide (j x < k x)) := by
  apply Fast.change (Fast.eq ((hk : Fast w _).take (hj.add (Len.const 1))) (hj.add (Len.const 1)))
  intro x
  simp only [List.cons.injEq,and_true,decide_eq_decide]
  constructor
  · intro h
    have := congrArg List.length h
    simp [rep] at this
    omega
  · intro h
    simpa [rep] using h

theorem choose_time {u v : ∀ x, Fin (n x + 1)} {c : X → Bool}
    (hc : Bit w c) (hu : Idx w u) (hv : Idx w v) :
    Idx w (fun x => if c x then u x else v x) := by
  exact (hc.branch hu hv).change fun x => by cases h : c x <;> simp [h]

variable (h : Fast w (fun x => (a x).word)) (hc : Mask w cut) (hb : Mask w b)
section
variable {i : ∀ x, Fin (e x)} {j : ∀ x, Fin (n x)}
    (hi : Idx w i) (hj : Idx w j)
include h hb hi

theorem up_time : Bit w (fun x => (a x).up (rank (b x)) (i x)) :=
  less_time (rank_time (n_time h) hb _ (left_time h i hi))
            (rank_time (n_time h) hb _ (right_time h i hi))

theorem parent_time : Idx w (fun x => (a x).parent (rank (b x)) (i x)) :=
  choose_time (up_time h hb hi) (left_time h i hi) (right_time h i hi)

theorem child_time : Idx w (fun x => (a x).child (rank (b x)) (i x)) :=
  choose_time (up_time h hb hi) (right_time h i hi) (left_time h i hi)

theorem payload_time : Fast w (fun x => (a x).payload (rank (b x)) (i x)) :=
  (Plan.EmitPlane.number_time (parent_time h hb hi)).cat (pin_time h i hi)

include hc

theorem bad_time : Bit w (fun x => (a x).bad (cut x) (rank (b x)) (i x)) :=
  joinB (fun y z => !y && z) (Mask.test hc hi)
    (eqNat (rank_time (n_time h) hb _ (left_time h i hi))
           (rank_time (n_time h) hb _ (right_time h i hi)))

include hj

theorem incoming_time :
    Bit w (fun x => (a x).incoming (cut x) (rank (b x)) (j x) (i x)) :=
  joinB (fun y z => !y && z) (Mask.test hc hi)
    (Idx.eq (child_time h hb hi) hj.succ)

end

include h hc hb

theorem miss_time {j : ∀ x, Fin (n x)} (hj : Idx w j) :
    Bit w (fun x => (a x).miss (cut x) (rank (b x)) (j x)) := by
  have inn := incoming_time (a:=fun z : Mark e => a z.1) (b:=fun z => b z.1)
    (cut:=fun z => cut z.1) (i:=fun z => z.2) (j:=fun z => j z.1)
    (h.lift e) (hc.lift e) (hb.lift e) (idx w e) (hj.lift e)
  have k := picks_fast (e_time h)
    (p:=fun x => (a x).incoming (cut x) (rank (b x)) (j x)) inn
  exact joinB (fun y _ => !y) (eqNat k (Len.const 1)) (Bit.const false)

theorem output_row {j : ∀ x, Fin (n x)} (hj : Idx w j) :
    Fast w (fun x => (List.finRange (e x)).flatMap (fun i =>
      if (a x).incoming (cut x) (rank (b x)) (j x) i
      then (a x).payload (rank (b x)) i else [])) := by
  have inn := incoming_time (a:=fun z : Mark e => a z.1) (b:=fun z => b z.1)
    (cut:=fun z => cut z.1) (i:=fun z => z.2) (j:=fun z => j z.1)
    (h.lift e) (hc.lift e) (hb.lift e) (idx w e) (hj.lift e)
  have col := payload_time (a:=fun z : Mark e => a z.1) (b:=fun z => b z.1)
    (i:=fun z => z.2) (h.lift e) (hb.lift e) (idx w e)
  exact loop (e_time h) (inn.branch col (Fast.const []))

theorem output_time :
    Fast w (fun x => (a x).output (cut x) (rank (b x))) :=
  (header_time h).cat (loop (n_time h)
    (output_row (a:=fun z : Mark n => a z.1) (b:=fun z => b z.1)
    (cut:=fun z => cut z.1) (j:=fun z => z.2)
    (h.lift n) (hc.lift n) (hb.lift n) (idx w n)))

theorem good_time :
    Bit w (fun x => decide (rank (b x) 0 = 0) &&
      decide (picks ((a x).bad (cut x) (rank (b x))) = 0) &&
      decide (picks ((a x).miss (cut x) (rank (b x))) = 0)) := by
  have p := rank_time (n_time h) hb _ (Idx.zero w n)
  have q := picks_fast (e_time h)
    (p:=fun x => (a x).bad (cut x) (rank (b x)))
    (bad_time (a:=fun z : Mark e => a z.1) (b:=fun z => b z.1)
      (cut:=fun z => cut z.1) (i:=fun z => z.2)
      (h.lift e) (hc.lift e) (hb.lift e) (idx w e))
  have s := picks_fast (n_time h)
    (p:=fun x => (a x).miss (cut x) (rank (b x)))
    (miss_time (a:=fun z : Mark n => a z.1) (b:=fun z => b z.1)
      (cut:=fun z => cut z.1) (j:=fun z => z.2)
      (h.lift n) (hc.lift n) (hb.lift n) (idx w n))
  exact joinB (· && ·) (joinB (· && ·) (eqNat p (Len.const 0)) (eqNat q (Len.const 0)))
      (eqNat s (Len.const 0))
end Mesh
