import ValidationLogic
import SampleEnum

namespace NetSpace.Validation
open Bloom Spatial Search.Binary Search.Binary.Gen Search.Binary.Turn Plan.EmitPlane
open Mesh Geometry
open Complexity (pairWords)
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
noncomputable section
set_option maxHeartbeats 120000
set_option maxRecDepth 8000

variable {X Y : Type} {w : X → Word} {v : Y → Word} {n e : X → Nat}
  {a : ∀ x, Mesh.Data (n x) (e x)}

open NetSpace.Sampling
open ConvexUnfolding.SectionF.RegisteredIteration (iter)

abbrev Table (w : X → Word) {n e : X → Nat} (a : ∀ x, Mesh.Data (n x) (e x)) :=
  Fast w (fun x => (a x).word)

namespace Table
variable (h : Table w a)
include h

theorem faces : Len w (fun x => n x+1) := (n_time h).add (Len.const 1)

theorem edges : Len w e := e_time h

theorem vertices : Len w (fun x => (a x).vertices.length) :=
  ((header_time h).numTail.capped (header_time h).len).change fun x =>
    congrArg rep (Record.count_ok (a x))

theorem data : Fast w (fun x => (a x).vertices.flatMap Target.point ++ Record.table (a x)) :=
  (header_time h).numTail.numTail.change fun x => Record.body_ok (a x)

omit h in
private theorem one {q : X → ℚ} {f : X → Word}
    (b : Fast w (fun x => Target.scalar (q x) ++ f x)) : Q w q ∧ Fast w f := by
  have r := Dilate.read_q b
  have t := b.after
  simp only [scalar_read] at r t
  exact ⟨r,t⟩

omit h in
private theorem three {p : X → Target.PointQ} {f : X → Word}
    (b : Fast w (fun x => Target.point (p x) ++ f x)) : PointQ w p ∧ Fast w f := by
  simp only [Target.point,List.append_assoc] at b
  obtain ⟨k,l⟩ := one b
  obtain ⟨g,z⟩ := one l
  obtain ⟨s,t⟩ := one z
  exact ⟨⟨k,g,s⟩,t⟩

omit h in
private theorem readVertex (xs : List Target.PointQ) (u : Word) (i : Fin xs.length) :
    ∃ r, skip i.val (xs.flatMap Target.point ++ u) = Target.point (xs.get i) ++ r := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨xs.flatMap Target.point ++ u,by rw [List.flatMap_cons,List.append_assoc]; rfl⟩
    | succ i =>
      change ∃ r, skip (i.val + 1) _ = Target.point (xs.get i) ++ r
      simp only [skip,List.flatMap_cons,Target.point,List.append_assoc,scalar_read]
      simpa only [Target.point,List.append_assoc] using ih i

def xyz (p : Tuple) : Point := (p 0,p 1,p 2)

omit h in
private theorem triple_eq (p : Tuple) : triple p = Target.point (xyz p) := by
  have e : List.finRange 3 = [0,1,2] := by decide
  simp [Search.Binary.triple,e,Target.point,xyz]

omit h in
private theorem readPlane {m : Nat} (xs : Fin m → Tuple × ℚ) (i : Fin m) :
    ∃ r, iter afterFace i.val ((List.finRange m).flatMap (fun j => faceWord (xs j))) =
       Target.point (xyz (xs i).1) ++ (Target.scalar (xs i).2 ++ r) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    have go (p : Tuple × ℚ) (r : Word) : afterFace (faceWord p ++ r) = r := by
      simp only [afterFace,more3,faceWord,triple_eq,Target.point,List.append_assoc,scalar_read]
    cases i using Fin.cases with
    | zero =>
      refine ⟨(List.finRange m).flatMap (fun j => faceWord (xs j.succ)),?_⟩
      simp only [Fin.val_zero,iter,faceWord,triple_eq,List.append_assoc]
    | succ i =>
      rw [Fin.val_succ,iter,go]
      exact ih (fun i => xs i.succ) i

theorem vertex {i : ∀ x, Index (a x)} (u : Idx w i) :
    PointQ w (fun x => (a x).vertices.get (i x)) := by
  choose r hr using fun x => readVertex (a x).vertices (Record.table (a x)) (i x)
  exact (three (f:=r) ((h.data.skip u).change hr)).1

theorem plane {f : ∀ x, Fin (n x+1)} (u : Idx w f) :
    PointQ w (fun x => xyz ((a x).planes (f x)).1) ∧
    Q w (fun x => ((a x).planes (f x)).2) := by
  have t : Fast w (fun x => Record.table (a x)) :=
    (h.data.skip h.vertices).change fun _ => skip_read _ _
  choose r hr using fun x => readPlane (a x).planes (f x)
  have b := (t.iter face_shrink u).change hr
  obtain ⟨l,g⟩ := three b
  exact ⟨l,(one g).1⟩

theorem pin {i : ∀ x, Fin (e x)} (u : Idx w i) :
    PointQ w (fun x => xyz ((a x).pin (i x))) := by
  refine (three (f:=fun _ => []) ((pin_time h i u).change ?_)).1
  intro x
  rw [List.append_nil,triple_eq]

theorem pull (f : Y → X) (g : Fast v (fun y => w (f y))) :
    Table v (fun y => a (f y)) := h.via f g

theorem liftBy (m : X → Nat) : Table (more w m) (fun y => a y.1) := h.lift m

end Table

structure Vec (w : X → Word) (p : X → V) : Prop where
  one : Scalar w (fun x => (p x).1)
  two : Scalar w (fun x => (p x).2.1)
  three : Scalar w (fun x => (p x).2.2)

namespace Vec
variable {p q : X → V}

theorem point {f : X → Point} (h : PointQ w f) : Vec w (fun x => Sampling.real (f x)) :=
  ⟨Scalar.rational h.1,Scalar.rational h.2.1,Scalar.rational h.2.2⟩

theorem via (h : Vec w p) (f : Y → X) (g : Fast v (fun y => w (f y))) :
    Vec v (fun y => p (f y)) :=
  ⟨h.one.via f g,h.two.via f g,h.three.via f g⟩

theorem lift (h : Vec w p) (m : X → Nat) : Vec (more w m) (fun y => p y.1) :=
  h.via Sigma.fst (outer w m)

theorem inner (h : Vec w p) (g : Vec w q) : Scalar w (fun x => dot (p x) (q x)) :=
  ((h.one.mul g.one).add (h.two.mul g.two)).add (h.three.mul g.three)

theorem eq (h : Vec w p) (g : Vec w q) : Can w (fun x => p x = q x) :=
  ((h.one.eq g.one).and ((h.two.eq g.two).and (h.three.eq g.three))).change fun x => by
    simp [Prod.ext_iff]

theorem atCoord (h : Vec w p) (k : Fin 3) : Scalar w (fun x => coord k (p x)) := by
  by_cases b : k = 0
  · simp only [coord,ite_eq_left b]; exact h.one
  by_cases c : k = 1
  · simp only [coord,ite_eq_right b,ite_eq_left c]; exact h.two
  simp only [coord,ite_eq_right b,ite_eq_right c]
  exact h.three

end Vec

namespace Table
variable (h : Table w a)
include h

theorem corner {i : ∀ x, Index (a x)} (u : Idx w i) :
    Vec w (fun x => atV (a x) (i x)) := by
  have eq (x : X) : atV (a x) (i x) = Sampling.real ((a x).vertices.get (i x)) := by
    simp [atV,vertexAt,List.getD,(i x).isLt,Sampling.real,Target.real]
  simp only [eq]
  exact Vec.point (h.vertex u)

theorem valGap {p : X → V} (k : Vec w p) {f : ∀ x, Fin (n x+1)} (u : Idx w f) :
    Scalar w (fun x => gap (a x) (f x) (p x)) :=
  (Scalar.rational (h.plane u).2).sub ((Vec.point (h.plane u).1).inner k)

theorem inPoly {p : X → V} (k : Vec w p) : Can w (fun x => inside (a x) (p x)) := by
  unfold inside
  refine allFin h.faces ?_
  exact Scalar.zero.le ((h.liftBy _).valGap (k.lift _) (idx _ _))

theorem preserves {p q : X → V} (k : Vec w p) (l : Vec w q) :
    Can w (fun x => keeps (a x) (p x) (q x)) := by
  unfold keeps
  refine allFin h.faces ?_
  exact (((h.liftBy _).valGap (k.lift _) (idx _ _)).eq Scalar.zero).imp
    (((h.liftBy _).valGap (l.lift _) (idx _ _)).eq Scalar.zero)

end Table

end
end NetSpace.Validation
