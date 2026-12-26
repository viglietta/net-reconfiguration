import FlatRules

namespace NetSpace
open Complexity SingleCut

structure Record where
  n : Nat
  e : Nat
  mesh : Mesh.Data n e
  start : Masks.Mask e
  goal : Masks.Mask e

def Record.word (x : Record) : Word :=
  pairWords x.mesh.word (pairWords (Bridge.hinges x.start) (Bridge.hinges x.goal))

def Instance.record (x : Instance) : Record := ⟨x.n,x.e,x.mesh,x.start,x.goal⟩

@[simp] theorem Instance.record_word (x : Instance) : x.record.word = x.word := rfl

end NetSpace
