import Blooming.SearchInput
import Blooming.SearchMap

namespace Mesh
open Bloom Bloom.Search Bloom.Search.Binary
open Complexity (pairWords)
open ConvexUnfolding.SectionI.Reg (rep)

structure Data (n e : Nat) where
  vertices : List Target.PointQ
  planes : Fin (n+1) → Tuple × ℚ
  left : Fin e → Fin (n+1)
  right : Fin e → Fin (n+1)
  pin : Fin e → Tuple
  u : Fin e → Nat
  v : Fin e → Nat

variable {n e : Nat}
namespace Data

def header (a : Data n e) : Word :=
  Target.natural n ++ Target.natural a.vertices.length ++ a.vertices.flatMap Target.point ++
    (List.finRange (n+1)).flatMap (fun i => faceWord (a.planes i))

def row (a : Data n e) (i : Fin e) : Word :=
  pairWords (rep (a.left i).val) (pairWords (rep (a.right i).val)
    (pairWords (rep (a.u i)) (pairWords (rep (a.v i)) (triple (a.pin i)))))

def rows (a : Data n e) : Word :=
  (List.finRange e).flatMap (fun i => pairWords (a.row i) [])

def word (a : Data n e) : Word :=
  pairWords (rep n) (pairWords (rep e) (pairWords a.header a.rows))

def joins (a : Data n e) (i : Fin e) (f g : Fin (n+1)) : Prop :=
  (a.left i = f ∧ a.right i = g) ∨ (a.left i = g ∧ a.right i = f)

end Data

structure Assignment (a : Data n e) (cut : Fin e → Bool) (p : Packet n)
    (edge : Fin n → Fin e) : Prop where
  planes : (extract p).planes = a.planes
  retained : ∀ i, cut i = false ↔ ∃ j, edge j = i
  distinct : Function.Injective edge
  incidence : ∀ j, a.joins (edge j) (p.tree.parent j) j.succ
  pins : ∀ j, (extract p).joints j = (p.tree.parent j,a.pin (edge j))

def Layout (a : Data n e) (cut : Fin e → Bool) (p : Packet n) : Prop :=
  ∃ edge, Assignment a cut p edge

end Mesh
