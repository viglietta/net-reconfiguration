import FlatSurface
import FlatPivot
import ReachGeneric
import EndSpace
import MeshLayout

namespace NetSpace
open Bloom Spatial Search Mesh SingleCut Complexity
open Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn
set_option maxHeartbeats 240000
variable {n e : Nat}

def exchange (a b : Masks.Mask e) :=
  ∃ i j, a i = true ∧ b i = false ∧ a j = false ∧ b j = true ∧
    ∀ k, k ≠ i → k ≠ j → a k = b k

def allowed (d : Data n e) (how : Option Bool) (a b : Masks.Mask e) :=
  match how with
  | none => True
  | some cap => pivot cap d a b

def Step (d : Data n e) (m : Mode) (how : Option Bool) (a b : Masks.Mask e) :=
  Net d m a ∧ Net d m b ∧ exchange a b ∧ allowed d how a b

structure Instance where
  n : Nat
  e : Nat
  mesh : Data n e
  valid : ∃ d, Surface mesh d
  start : Masks.Mask e
  goal : Masks.Mask e

def Instance.word (x : Instance) : Word :=
  pairWords x.mesh.word (pairWords (Bridge.hinges x.start) (Bridge.hinges x.goal))

def Instance.problem (x : Instance) (m : Mode) (how : Option Bool) :=
  Net x.mesh m x.start ∧ Net x.mesh m x.goal ∧ Reach (Step x.mesh m how) x.start x.goal

def KnowsNets (m : Mode) :=
  ∀ {X : Type} {w : X → Word} {N E : X → Nat}
    (d : ∀ x, Data (N x) (E x)) (a : ∀ x, Masks.Mask (E x)),
    (∀ x, ∃ D, Surface (d x) D) → Fast w (fun x => (d x).word) → Mask w a →
    Can w (fun x => Net (d x) m (a x))

variable {X : Type} {w : X → Word} {N E : X → Nat}
    {d : ∀ x, Data (N x) (E x)} {a b : ∀ x, Masks.Mask (E x)}

theorem step_check {m : Mode} (hn : KnowsNets m) (how : Option Bool)
    (s : ∀ x, ∃ D, Surface (d x) D) (h : Fast w (fun x => (d x).word))
    (ha : Mask w a) (hb : Mask w b) :
    Can w (fun x => Step (d x) m how (a x) (b x)) := by
  have al : Can w (fun x => allowed (d x) how (a x) (b x)) := by
    cases how with
    | none => exact Can.const True
    | some cap => exact pivot_space cap h ha hb
  have ch : Can w (fun x => exchange (a x) (b x)) :=
    ((change_fast (e_time h) ha hb).and
      (change_fast (e_time h) hb ha)).change (fun _ => changed_iff)
  exact (hn d a s h ha).and ((hn d b s h hb).and (ch.and al))

theorem search {m : Mode} (hn : KnowsNets m) (how : Option Bool) :
    Can Instance.word (fun x => x.problem m how) := by
  have base := Fast.self Instance.word
  have h : Fast Instance.word (fun x => x.mesh.word) := front base
  have ha : Mask Instance.word Instance.start := front (back base)
  have hb : Mask Instance.word Instance.goal := back (back base)
  have dec : Can Instance.word (fun x => Reach (Step x.mesh m how) x.start x.goal) := by
    apply Can.reachable (R:=fun x => Step x.mesh m how) ha hb
    let code : Can.Pair Instance.e → Word := fun y =>
      pairWords y.1.word (pairWords (Bridge.hinges y.2.1) (Bridge.hinges y.2.2))
    have t := Fast.self code
    have g : Fast code (fun y => y.1.word) := front t
    have st : Fast code (fun y => y.1.mesh.word) := h.via (fun y : Can.Pair Instance.e => y.1) g
    have left : Mask code (fun y => y.2.1) := front (back t)
    have right : Mask code (fun y => y.2.2) := back (back t)
    exact @step_check (Can.Pair Instance.e) code (fun y => y.1.n) (fun y => y.1.e)
      (fun y => y.1.mesh) (fun y => y.2.1) (fun y => y.2.2) m hn how
      (fun y => y.1.valid) st left right
  have first := hn (w:=Instance.word) Instance.mesh Instance.start Instance.valid h ha
  have last := hn (w:=Instance.word) Instance.mesh Instance.goal Instance.valid h hb
  exact first.and (last.and dec)

theorem test_nets (m : Mode) : KnowsNets m := by
  intro U u j k data cuts s tables states
  obtain ⟨L,ps,ok⟩ := RealSpace.FlatNet.space m
  refine (can_layout data cuts tables states L ps).change fun x => ?_
  obtain ⟨D,t⟩ := s x
  rw [net_ok t m]
  exact exists_congr fun p => and_congr_right fun _ => ok _ _ _

theorem membership (m : Mode) (how : Option Bool) :
    ∃ L : Language, Bridge.TapeSpace.InPSPACE L ∧ ∀ x : Instance, L x.word ↔ x.problem m how :=
  search (test_nets m) how


end NetSpace
