import WireData
import MeshRead
import Blooming.ScaleWordRead

namespace NetSpace.Triangle.Input
open Complexity (pairWords)
open ConvexUnfolding Bloom
open Search.Binary Search.Binary.Gen
open BinaryTarget (points)
open RationalArea (Q3)
open SectionE.RegisteredPairMaps (firstWord_pair secondWord_pair)
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (ratWord)

private def incidence (x : Input) :=
  pairWords x.form.word (pairWords (Bridge.hinges x.a) (Bridge.hinges x.b))

private def tailPlanes (x : Input) :=
  (List.finRange (x.n+1)).flatMap (fun i => faceWord (x.form.planes i))

private theorem split_header (x : Input) :
    x.form.header = Target.natural x.n ++
      (Target.natural (points x.data).length ++
        (((points x.data).map point).flatMap Target.point ++ tailPlanes x)) := by
  simp only [Mesh.Data.header,tailPlanes,List.append_assoc,form,List.length_map]

private theorem vertex_count :
    Len incidence (fun x => (points x.data).length) := by
  have header : Fast incidence (fun x => x.form.header) :=
    Mesh.header_time (a:=fun x : Input => x.form) (Mesh.front (Fast.self incidence))
  apply Fast.change (header.numTail.capped header.len)
  intro x
  have v := point_size ((points x.data).map point)
  rw [List.length_map] at v
  have b : (points x.data).length ≤ x.form.header.length := by
    rw [split_header]
    simp only [List.length_append]
    omega
  simp only [split_header,number_read]
  rw [split_header] at b
  rw [min_eq_left b]

private theorem vertex_field :
    Fast incidence (fun x => ((points x.data).map point).flatMap Target.point ++ tailPlanes x) := by
  have header : Fast incidence (fun x => x.form.header) :=
    Mesh.header_time (a:=fun x : Input => x.form) (Mesh.front (Fast.self incidence))
  apply header.numTail.numTail.change
  intro x
  simp only [split_header,number_read]

private def read (u : Word) : Word :=
  pairWords (ratWord (scalar u).1)
    (pairWords (ratWord (scalar (scalar u).2).1) (ratWord (scalar (scalar (scalar u).2).2).1))

private theorem read_eq (xs : List Q3) (u : Word) :
    (List.finRange xs.length).flatMap (fun i =>
      pairWords (read (skip i.val ((xs.map point).flatMap Target.point ++ u))) []) =
    Bridge.Emit.points xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons,List.finRange_succ,List.flatMap_cons,
      List.flatMap_map,Fin.val_zero,Fin.val_succ,skip,Target.point,List.append_assoc,scalar_read] at ih ⊢
    have add (a b : Word) : pairWords a [] ++ b = pairWords a b := by simp [pairWords]
    rw [add,ih]
    simp only [read,scalar_read]
    rfl

private theorem vertex_table :
    Fast incidence (fun x => Bridge.Emit.points (points x.data)) := by
  let n := fun x : Input => (points x.data).length
  have tail := (vertex_field.lift n).skip (idx incidence n)
  have part := (Dilate.read_q tail).pair
    ((Dilate.read_q tail.after).pair (Dilate.read_q tail.after.after))
  refine (loop vertex_count (part.pair (Fast.const []))).change ?_
  intro x
  exact read_eq (points x.data) (tailPlanes x)

theorem inverse_poly :
    ∃ g : Complexity.Word → Complexity.Word, Complexity.PolyTime g ∧ ∀ x : Input,
      g (Complexity.pairWords x.form.word
        (Complexity.pairWords (Bridge.hinges x.a) (Bridge.hinges x.b))) = x.word := by
  have masks : Fast incidence (fun x => pairWords (Bridge.hinges x.a) (Bridge.hinges x.b)) :=
    Mesh.back (Fast.self incidence)
  have h : Fast incidence (fun x => x.fullWord) := by
    apply (((vertex_table.pair (Fast.const [])).pair masks).call Bridge.Tri.restore_poly).change
    intro x
    rw [← x.restore]
    simp only [Bridge.Tri.restore,word,Bridge.Tri.word,firstWord_pair,secondWord_pair]
  exact (h.call Bridge.Tri.erase_poly).change fun x => x.erase

end NetSpace.Triangle.Input
