import Record
import MeshRead
import Blooming.SearchSkip

namespace NetSpace.Record
open Bloom Search.Binary Search.Binary.Gen
open Complexity (pairWords)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredIteration (iter)
set_option maxHeartbeats 520000
set_option maxRecDepth 6000

def countV (w : Word) : Nat := min (number (number w).2).1 w.length
def body (w : Word) : Word := (number (number w).2).2

def readPoint (w : Word) : Target.PointQ :=
  ((scalar w).1,(scalar (scalar w).2).1,(scalar (scalar (scalar w).2).2).1)

def vertices (k : Nat) (w : Word) : List Target.PointQ :=
  (List.finRange k).map (fun i => readPoint (skip i.val w))

def planes (n : Nat) (w : Word) := (readMany readFace (n+1) w).1

def index (n : Nat) (w : Word) : Fin (n+1) :=
  ⟨min w.length n,Nat.lt_succ_of_le (min_le_right _ _)⟩

def row (t : Word) (i : Nat) := firstWord (iter Mesh.skipRow i t)

def meshOf (n e : Nat) (h t : Word) : Mesh.Data n e where
  vertices := vertices (countV h) (body h)
  planes := planes n (skip (countV h) (body h))
  left := fun i => index n (firstWord (row t i.val))
  right := fun i => index n (firstWord (secondWord (row t i.val)))
  u := fun i => (firstWord (secondWord (secondWord (row t i.val)))).length
  v := fun i => (firstWord (secondWord (secondWord (secondWord (row t i.val))))).length
  pin := fun i => (readMany scalar 3
    (secondWord (secondWord (secondWord (secondWord (row t i.val)))))).1

def assemble (nw ew h t a b : Word) : Record :=
  ⟨nw.length,ew.length,meshOf nw.length ew.length h t,
    Bridge.Binary.cuts ew.length a,Bridge.Binary.cuts ew.length b⟩

def parse (w : Word) : Record :=
  let m := firstWord w
  let q := secondWord w
  let d := secondWord (secondWord m)
  assemble (firstWord m) (firstWord (secondWord m))
    (firstWord d) (secondWord d) (firstWord q) (secondWord q)

theorem points_ok (xs : List Target.PointQ) (t : Word) :
    vertices xs.length (xs.flatMap Target.point ++ t) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    unfold vertices at ih ⊢
    simp only [List.length_cons,List.finRange_succ,List.map_cons,List.map_map,List.flatMap_cons,
      Function.comp_def,Fin.val_zero,Fin.val_succ,skip,Target.point,List.append_assoc,scalar_read] at ih ⊢
    rw [ih]
    simp only [readPoint,scalar_read]

variable {n e : Nat}
def table (d : Mesh.Data n e) :=
  (List.finRange (n+1)).flatMap (fun i => faceWord (d.planes i))

theorem body_ok (d : Mesh.Data n e) :
    body d.header = d.vertices.flatMap Target.point ++ table d := by
  simp only [body,Mesh.Data.header,List.append_assoc,number_read,table]

theorem count_ok (d : Mesh.Data n e) : countV d.header = d.vertices.length := by
  have b : d.vertices.length ≤ d.header.length := by
    have q := point_size d.vertices
    simp only [Mesh.Data.header,List.length_append]
    omega
  unfold countV
  apply Eq.trans _ (min_eq_left b)
  simp only [Mesh.Data.header,List.append_assoc,number_read]

theorem planes_ok (d : Mesh.Data n e) :
    planes n (table d) = d.planes := by
  have h := many_read readFace faceWord readFace_ok d.planes []
  rw [List.append_nil] at h
  exact congrArg Prod.fst h

private theorem index_ok (i : Fin (n+1)) : index n (rep i.val) = i := by
  apply Fin.ext
  simp [index,rep,Nat.le_of_lt_succ i.isLt]

private theorem row_ok (d : Mesh.Data n e) (i : Fin e) :
    row d.rows i.val = d.row i := Mesh.read_row d.row i

theorem pin_ok (p : Tuple) : (readMany scalar 3 (triple p)).1 = p := by
  have h := triple_read p []
  rw [List.append_nil] at h
  exact congrArg Prod.fst h

theorem mesh_ok (d : Mesh.Data n e) : meshOf n e d.header d.rows = d := by
  simp only [meshOf,count_ok,body_ok,points_ok,skip_read,planes_ok,row_ok,Mesh.Data.row,
    firstWord_pair,secondWord_pair,pin_ok,index_ok]
  simp only [rep,List.length_replicate]

@[simp] theorem parse_word (x : Record) : parse x.word = x := by
  obtain ⟨n,e,d,a,b⟩ := x
  simp only [parse,word,Mesh.Data.word,firstWord_pair,secondWord_pair]
  rw [assemble,rep,rep,List.length_replicate,List.length_replicate,mesh_ok,
    Bridge.Binary.read,Bridge.Binary.read]

theorem word_injective : Function.Injective word :=
  Function.LeftInverse.injective (g:=parse) parse_word

end NetSpace.Record
