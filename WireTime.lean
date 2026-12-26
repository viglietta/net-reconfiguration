import WirePlanes

namespace NetSpace.Triangle.Input
open Complexity Bloom.Search.Binary.Gen
open Bloom.Plan.EmitPlane (number_time)
open Wire

theorem form_poly :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x : Input, f x.word = x.form.word := by
  have h : Fast Input.word (fun a => a.word) := Fast.self _
  have v : Len Input.word (fun a => a.form.vertices.length) :=
    (countV (x:=id) h).change fun _ => by simp [form]
  have t := countN (x:=id) h
  have header : Fast Input.word (fun a => a.form.header) :=
    (((number_time t).cat (number_time v)).cat (printVertices (x:=id) h)).cat planes
  exact t.pair ((countE (x:=id) h).pair (header.pair rows))

end NetSpace.Triangle.Input
