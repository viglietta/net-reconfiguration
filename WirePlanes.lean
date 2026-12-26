import WireRows

namespace NetSpace.Triangle.Wire
open Bridge Complexity ConvexUnfolding
open BinaryTarget (points faceLabels pointAt FacetLabel normal signs)
open RationalArea (Q3 dot3)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open SectionI.Reg (rep natBits natBits_value unaryClampW_polyTime unaryClampW_spec)
open SectionG.EdgeIntegration
open Bloom.Search.Binary.Gen
open Bloom.Plan.EmitPlane (Q number_time)

variable {A : Type} {w : A → Word} {x : A → Input}

open Bloom
open SectionF.RegisteredListFold (allWith allWith_polyTime allWith_spec)
open SectionF.SupportingPlaneProgram (nonpos signW nonpos_polyTime signW_polyTime all_nonpos)
open Bloom.Search.Binary (faceWord)
open Input (out support point)
open RationalArea (sub3)

abbrev Vec (w : A → Word) (p : A → Q3) :=
  Bloom.Plan.EmitPlane.Vector w (fun a => point (p a))

theorem subtract {p q : A → Q3} (u : Vec w p) (v : Vec w q) : Vec w (fun a => sub3 (p a) (q a)) :=
  ⟨u.fst.sub v.fst,u.snd.sub v.snd,u.thd.sub v.thd⟩

theorem sign_scalar {d : A → Bool} {t : A → ℚ} (h : Bit w d) (u : Q w t) :
    Q w (fun a => if d a then t a else -t a) := by
  apply (h.branch u ((Q.const 0).sub u)).change
  intro a
  cases e : d a <;> simp [e]

theorem orient {d : A → Bool} {p : A → Q3} (h : Bit w d) (u : Vec w p) :
    Vec w (fun a => if d a then p a else ⟨-(p a).x,-(p a).y,-(p a).z⟩) := by
  refine ⟨(sign_scalar h u.fst).change ?_,(sign_scalar h u.snd).change ?_,(sign_scalar h u.thd).change ?_⟩
  all_goals intro a; cases e : d a <;> simp [e,point]

theorem plane {vs : A → List Q3} {f : A → FacetLabel}
    (c : Fast w (fun a => Emit.points (vs a)))
    (t : Fast w (fun a => Emit.Facet.code (f a)))
    (m : ∀ a, f a ∈ BinaryTarget.candidates (vs a).length) :
    Fast w (fun a => faceWord (support (vs a) (f a))) := by
  have p : Fast w (fun a => pairWords (pairWords
      (Emit.pointWord (pointAt (vs a) (f a).a))
      (pairWords (Emit.pointWord (pointAt (vs a) (f a).b))
        (Emit.pointWord (pointAt (vs a) (f a).c)))) (Emit.points (vs a))) :=
    ((c.pair t).call Emit.Facet.pack_poly).change fun a => Emit.Facet.pack_spec _ _ (m a)
  have h : Bit w (fun a => (signs (vs a) (f a)).all (fun s => decide (s ≤ 0))) := by
    apply Fast.change (p.call (allWith_polyTime _ (nonpos_polyTime _ signW_polyTime)))
    intro a
    simp only [Emit.points,allWith_spec,signs]
    rw [all_nonpos _ _ _ (pointAt (vs a) (f a).a) (pointAt (vs a) (f a).b) (pointAt (vs a) (f a).c)
      (Emit.represents _) (Emit.represents _) (Emit.represents _) _ _ (Emit.Facet.point_list (vs a)),
      List.all_map]
    rfl
  have u := vector (Mesh.front (Mesh.front p))
  have v := vector (Mesh.front (Mesh.back (Mesh.front p)))
  have z := vector (Mesh.back (Mesh.back (Mesh.front p)))
  have r : Vec w (fun a => normal (vs a) (f a)) :=
    (subtract v u).cross (subtract z u)
  have b : Vec w (fun a => out (vs a) (f a)) := orient h r
  have n : Fast w (fun a => Search.Binary.triple (Input.tuple (out (vs a) (f a)))) :=
    b.print.change fun _ => (tuple_eq _).symm
  exact n.cat (b.dot u).print

theorem planes : Fast Input.word (fun a =>
    (List.finRange (a.n+1)).flatMap (fun i => faceWord (a.form.planes i))) := by
  let z := fun a : Input => a.n+1
  have h := outer Input.word z
  have t : Fast (more Input.word z) (fun a => faceWord (a.1.form.planes a.2)) :=
    plane (vs:=fun a : Mark z => points a.1.data) (f:=fun a => a.1.facet a.2)
      (vertices (x:=Sigma.fst) h)
      (facet (x:=Sigma.fst) (f:=fun a => a.2) h (idx Input.word z))
      (fun a => facet_mem a.1 a.2)
  exact loop (a:=z) (u:=fun a => faceWord (a.1.form.planes a.2))
    (countF (x:=id) (Fast.self Input.word)) t

end NetSpace.Triangle.Wire
